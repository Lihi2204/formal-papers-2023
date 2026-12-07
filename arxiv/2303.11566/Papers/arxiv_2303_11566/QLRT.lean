module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Detection in
   Human-sensor Systems under Quantum Prospect Theory using Bayesian Persuasion Frameworks",
   arXiv:2303.11566 (v2), https://arxiv.org/abs/2303.11566. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11566.Model
public import TauCeti.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Quantum Likelihood Ratio Test (QLRT) Optimality

This module formalizes Section 3 of Hu and Zhu
(`arXiv:2303.11566v2`):

1. Construction of the Quantum Likelihood Ratio Test (QLRT) orthogonal projector
   $P^*_\tau = \sum_{\eta_j > 0} |\eta_j\rangle\langle\eta_j|$ onto the strictly positive
   spectral subspace of the Hermitian likelihood difference $\rho_1 - \tau \rho_0$.
2. The Quantum Neyman–Pearson / Helstrom dominance inequality
   $\tau (P_F(P^*_\tau) - P_F(P')) \le P_D(P^*_\tau) - P_D(P')$ for all quantum effects
   $0 \le P' \le \mathbf{1}$.
3. The sharp repaired form of Proposition 1:
   - For any threshold $\tau \ge 0$, any increasing probability weighting function $w$ on $[0, 1]$
     (in particular $w(z; \epsilon) = z^\epsilon$ for all $\epsilon > 0$), and any quantum test
     $P'$ achieving the same detection rate $P_D(P') = P_D(P^*_\tau)$, the QLRT projector
     achieves both lower false alarm rate $P_F(P^*_\tau) \le P_F(P')$ and lower weighted risk
     $u(\rho_1, \rho_0, P^*_\tau, \Phi) \le u(\rho_1, \rho_0, P', \Phi)$.
   - In the linear weighting regime $\epsilon = 1$ ($w(z) = z$), $P^*_{\tau^*}$ at threshold
     $\tau^* = \frac{p_0 \mathrm{Re}\langle\Phi, \rho_0 \Phi\rangle (u_{01} - u_{00})}
     {p_1 \mathrm{Re}\langle\Phi, \rho_1 \Phi\rangle (u_{10} - u_{11})}$ is globally optimal over
     all quantum effects $0 \le P' \le \mathbf{1}$ without requiring matched detection rates.

## Main declarations

- `likelihoodDiff`, `isSymmetric_likelihoodDiff`, `qlrtSubspace`, `qlrtProjector`,
  `isStarProjection_qlrtProjector`, `isPositive_qlrtProjector`,
  `isPositive_one_sub_qlrtProjector`, `qlrtProjector_apply_eigenvectorBasis_of_pos`,
  `qlrtProjector_apply_eigenvectorBasis_of_nonpos`, `qlrtProjector_eq_sum_rankOne`,
  `qlrtProjector_apply_of_eigenvector_pos`, `qlrtProjector_apply_of_eigenvector_nonpos`: spectral
  construction and characterization of the QLRT projector.
- `quantum_neyman_pearson_ineq`, `helstrom_bayes_risk_le`: Quantum Neyman–Pearson dominance and
  Helstrom Bayes-risk optimality.
- `qlrt_falseAlarmRate_le_of_detectionRate_eq`,
  `qlrt_falseAlarmRate_le_of_detectionRate_eq_zero`,
  `qlrt_falseAlarmRate_le_of_detectionRate_eq_of_nonneg`, `qlrt_optimal_matched_detection`,
  `qlrt_optimal_power_weight`, `linearOptimalThreshold`, `qlrt_optimal_linear_weight`,
  `isOptimalReceiverMeasurement_qlrtProjector_linear`,
  `isOptimalReceiverMeasurement_qlrtProjector_prospectWeight_one`,
  `isOptimalReceiverMeasurement_zero_linear`: sharp repaired Proposition 1 for $\tau \ge 0$ and
  linear-weight `IsOptimalReceiverMeasurement` optimality.
- `antitone_falseAlarmRate_qlrtProjector`, `antitoneOn_detectionRate_qlrtProjector`: ROC
  threshold monotonicity of the QLRT false-alarm and detection rates.

## Source correspondence

- `main.tex` (`arXiv:2303.11566v2`):
  - Proposition 1 (`main.tex:288-314`), Eq. (7) (`main.tex:291`):
    `qlrtProjector`, `qlrtProjector_eq_sum_rankOne`, `quantum_neyman_pearson_ineq`,
    `helstrom_bayes_risk_le`, `qlrt_falseAlarmRate_le_of_detectionRate_eq`,
    `qlrt_falseAlarmRate_le_of_detectionRate_eq_zero`,
    `qlrt_falseAlarmRate_le_of_detectionRate_eq_of_nonneg`, `qlrt_optimal_matched_detection`,
    `qlrt_optimal_power_weight`, `linearOptimalThreshold`, `qlrt_optimal_linear_weight`,
    `isOptimalReceiverMeasurement_qlrtProjector_linear`,
    `isOptimalReceiverMeasurement_qlrtProjector_prospectWeight_one`,
    `isOptimalReceiverMeasurement_zero_linear`, `antitone_falseAlarmRate_qlrtProjector`,
    `antitoneOn_detectionRate_qlrtProjector`

## Formalization notes

See `Papers/arxiv_2303_11566/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2303_11566/Examples.lean` (`strict_qlrt_not_globally_optimal_counterexample`) for
why Proposition 1 requires matching detection rates (or
boundary randomization).
-/

public section

namespace Papers.arxiv_2303_11566

open scoped InnerProductSpace ComplexOrder TensorProduct

section QLRTDefinition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Hermitian likelihood difference operator $D(\tau) = \rho_1 - \tau \rho_0$ for threshold
$\tau \in \mathbb{R}$. -/
noncomputable def likelihoodDiff (ρ₁ ρ₀ : H →ₗ[ℂ] H) (τ : ℝ) : H →ₗ[ℂ] H :=
  ρ₁ - (τ : ℂ) • ρ₀

/-- Unfolding identity for `likelihoodDiff`. -/
lemma likelihoodDiff_def (ρ₁ ρ₀ : H →ₗ[ℂ] H) (τ : ℝ) :
    likelihoodDiff ρ₁ ρ₀ τ = ρ₁ - (τ : ℂ) • ρ₀ :=
  (rfl)

/-- `likelihoodDiff ρ₁ ρ₀ τ` is symmetric whenever `ρ₁` and `ρ₀` are symmetric and `τ : ℝ`. -/
theorem isSymmetric_likelihoodDiff {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) :
    (likelihoodDiff ρ₁ ρ₀ τ).IsSymmetric := by
  intro x y
  rw [likelihoodDiff_def, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hρ₁ x y, hρ₀ x y]

variable [FiniteDimensional ℂ H]

/-- Positive spectral subspace $\mathcal{H}_+(\tau) = \mathrm{span}\{|\eta_j\rangle : \eta_j > 0\}$
of the symmetric operator $\rho_1 - \tau \rho_0$. -/
noncomputable def qlrtSubspace {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) : Submodule ℂ H :=
  (isSymmetric_likelihoodDiff hρ₁ hρ₀ τ).positiveSpectralSubspace rfl

/-- Unfolding identity for `qlrtSubspace`. -/
lemma qlrtSubspace_def {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) :
    qlrtSubspace hρ₁ hρ₀ τ =
      (isSymmetric_likelihoodDiff hρ₁ hρ₀ τ).positiveSpectralSubspace rfl :=
  (rfl)

/-- Quantum Likelihood Ratio Test (QLRT) orthogonal projection
$P^*_\tau = \sum_{\eta_j > 0} |\eta_j\rangle\langle\eta_j|$ onto the strictly positive
eigenspace of $\rho_1 - \tau \rho_0$. -/
noncomputable def qlrtProjector {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) : H →ₗ[ℂ] H :=
  (qlrtSubspace hρ₁ hρ₀ τ).starProjection.toLinearMap

/-- Unfolding identity for `qlrtProjector`. -/
lemma qlrtProjector_def {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) :
    qlrtProjector hρ₁ hρ₀ τ = (qlrtSubspace hρ₁ hρ₀ τ).starProjection.toLinearMap :=
  (rfl)

/-- `qlrtProjector` is a self-adjoint idempotent (`IsStarProjection`). -/
theorem isStarProjection_qlrtProjector {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) :
    IsStarProjection (qlrtProjector hρ₁ hρ₀ τ) := by
  rw [qlrtProjector_def, LinearMap.isStarProjection_iff_isSymmetricProjection]
  refine ⟨?_, Submodule.starProjection_isSymmetric (K := qlrtSubspace hρ₁ hρ₀ τ)⟩
  ext x
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.starProjection_apply_mem (qlrtSubspace hρ₁ hρ₀ τ) x)

/-- `qlrtProjector` is a positive operator ($P^*_\tau \ge 0$). -/
theorem isPositive_qlrtProjector {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) :
    (qlrtProjector hρ₁ hρ₀ τ).IsPositive :=
  (LinearMap.isStarProjection_iff_isSymmetricProjection.mp
    (isStarProjection_qlrtProjector hρ₁ hρ₀ τ)).isPositive

/-- `1 - qlrtProjector` is a positive operator ($P^*_\tau \le \mathbf{1}$). -/
theorem isPositive_one_sub_qlrtProjector {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) :
    (1 - qlrtProjector hρ₁ hρ₀ τ).IsPositive := by
  have hcomp :
      1 - qlrtProjector hρ₁ hρ₀ τ =
        (qlrtSubspace hρ₁ hρ₀ τ)ᗮ.starProjection.toLinearMap := by
    rw [qlrtProjector_def, Submodule.starProjection_orthogonal']
    rfl
  rw [hcomp]
  have hstar :
      IsStarProjection ((qlrtSubspace hρ₁ hρ₀ τ)ᗮ.starProjection.toLinearMap) := by
    rw [LinearMap.isStarProjection_iff_isSymmetricProjection]
    refine ⟨?_,
      Submodule.starProjection_isSymmetric (K := (qlrtSubspace hρ₁ hρ₀ τ)ᗮ)⟩
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr
      (Submodule.starProjection_apply_mem (qlrtSubspace hρ₁ hρ₀ τ)ᗮ x)
  exact (LinearMap.isStarProjection_iff_isSymmetricProjection.mp hstar).isPositive

/-- On any eigenvector $|\eta_i\rangle$ of $\rho_1 - \tau \rho_0$ with strictly positive
eigenvalue $\eta_i > 0$, the QLRT projector acts as the identity:
$P^*_\tau |\eta_i\rangle = |\eta_i\rangle$. -/
theorem qlrtProjector_apply_eigenvectorBasis_of_pos {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ)
    (i : Fin (Module.finrank ℂ H))
    (hi : 0 < (isSymmetric_likelihoodDiff hρ₁ hρ₀ τ).eigenvalues rfl i) :
    qlrtProjector hρ₁ hρ₀ τ
      ((isSymmetric_likelihoodDiff hρ₁ hρ₀ τ).eigenvectorBasis rfl i) =
      (isSymmetric_likelihoodDiff hρ₁ hρ₀ τ).eigenvectorBasis rfl i := by
  set hD := isSymmetric_likelihoodDiff hρ₁ hρ₀ τ
  set b := hD.eigenvectorBasis rfl
  rw [qlrtProjector_def, ContinuousLinearMap.coe_coe, Submodule.starProjection_eq_self_iff,
    qlrtSubspace_def, hD.mem_positiveSpectralSubspace_iff rfl]
  intro j hj
  have hji : j = i := by
    by_contra hne
    have hcoeff : b.toBasis.repr (b i) j = 0 := by
      change b.repr (b i) j = 0
      rw [b.repr_apply_apply]
      exact orthonormal_iff_ite.mp b.orthonormal j i |> fun h ↦ by simp [h, hne]
    exact Finsupp.mem_support_iff.mp hj hcoeff
  simpa [hji] using hi

/-- On any eigenvector $|\eta_i\rangle$ of $\rho_1 - \tau \rho_0$ with nonpositive eigenvalue
$\eta_i \le 0$, the QLRT projector vanishes: $P^*_\tau |\eta_i\rangle = 0$. -/
theorem qlrtProjector_apply_eigenvectorBasis_of_nonpos {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ)
    (i : Fin (Module.finrank ℂ H))
    (hi : (isSymmetric_likelihoodDiff hρ₁ hρ₀ τ).eigenvalues rfl i ≤ 0) :
    qlrtProjector hρ₁ hρ₀ τ
      ((isSymmetric_likelihoodDiff hρ₁ hρ₀ τ).eigenvectorBasis rfl i) = 0 := by
  set hD := isSymmetric_likelihoodDiff hρ₁ hρ₀ τ
  set b := hD.eigenvectorBasis rfl
  rw [qlrtProjector_def, ContinuousLinearMap.coe_coe, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.mem_orthogonal']
  intro u hu
  rw [qlrtSubspace_def, hD.mem_positiveSpectralSubspace_iff rfl] at hu
  rw [← b.sum_repr u, inner_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [inner_smul_right]
  by_cases hj : b.repr u j = 0
  · simp [hj]
  · have hmem : j ∈ (b.toBasis.repr u).support := Finsupp.mem_support_iff.mpr hj
    have hpos : 0 < hD.eigenvalues rfl j := hu j hmem
    have hij : i ≠ j := fun h ↦ by subst h; linarith
    have horth : ⟪b i, b j⟫_ℂ = 0 := by
      simp [orthonormal_iff_ite.mp b.orthonormal i j, hij]
    simp [horth]

/-- Spectral outer-product representation
$P^*_\tau = \sum_{\eta_i > 0} |\eta_i\rangle\langle\eta_i|$ of the QLRT projector in the
orthonormal eigenbasis of $\rho_1 - \tau \rho_0$. -/
theorem qlrtProjector_eq_sum_rankOne {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ) :
    qlrtProjector hρ₁ hρ₀ τ =
      ∑ i ∈ Finset.univ.filter
        (fun i ↦ 0 < (isSymmetric_likelihoodDiff hρ₁ hρ₀ τ).eigenvalues rfl i),
        (InnerProductSpace.rankOne ℂ
          ((isSymmetric_likelihoodDiff hρ₁ hρ₀ τ).eigenvectorBasis rfl i)
          ((isSymmetric_likelihoodDiff hρ₁ hρ₀ τ).eigenvectorBasis rfl i) : H →ₗ[ℂ] H) := by
  set hD := isSymmetric_likelihoodDiff hρ₁ hρ₀ τ
  set b := hD.eigenvectorBasis rfl
  set η := hD.eigenvalues rfl
  apply b.toBasis.ext
  intro j
  change qlrtProjector hρ₁ hρ₀ τ (b j) =
    (∑ i ∈ Finset.univ.filter (fun i ↦ 0 < η i),
      (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H)) (b j)
  rw [LinearMap.sum_apply]
  by_cases hpos : 0 < η j
  · rw [qlrtProjector_apply_eigenvectorBasis_of_pos hρ₁ hρ₀ τ j hpos]
    symm
    rw [Finset.sum_eq_single j]
    · simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
      rw [orthonormal_iff_ite.mp b.orthonormal j j]
      simp
      rfl
    · intro i _ hij
      simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
      rw [orthonormal_iff_ite.mp b.orthonormal i j]
      simp [hij]
    · intro hj
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩) hj
  · push Not at hpos
    rw [qlrtProjector_apply_eigenvectorBasis_of_nonpos hρ₁ hρ₀ τ j hpos]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_pos : 0 < η i := (Finset.mem_filter.mp hi).2
    have hij : i ≠ j := fun h ↦ by subst h; linarith
    simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
    rw [orthonormal_iff_ite.mp b.orthonormal i j]
    simp [hij]

/-- Any eigenvector $v$ of $\rho_1 - \tau \rho_0$ with strictly positive real eigenvalue $c > 0$
lies in the positive spectral subspace and satisfies $P^*_\tau v = v$. -/
theorem qlrtProjector_apply_of_eigenvector_pos {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ)
    {v : H} {c : ℝ} (hc : 0 < c)
    (hv : likelihoodDiff ρ₁ ρ₀ τ v = (c : ℂ) • v) :
    qlrtProjector hρ₁ hρ₀ τ v = v := by
  set hD := isSymmetric_likelihoodDiff hρ₁ hρ₀ τ
  set b := hD.eigenvectorBasis rfl
  set η := hD.eigenvalues rfl
  rw [qlrtProjector_def, ContinuousLinearMap.coe_coe, Submodule.starProjection_eq_self_iff,
    qlrtSubspace_def, hD.mem_positiveSpectralSubspace_iff rfl]
  intro i hi
  have hne : b.toBasis.repr v i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hinner_ne : ⟪b i, v⟫_ℂ ≠ 0 := by
    change b.repr v i ≠ 0 at hne
    rwa [b.repr_apply_apply] at hne
  have hbi : likelihoodDiff ρ₁ ρ₀ τ (b i) = (η i : ℂ) • b i := hD.apply_eigenvectorBasis rfl i
  have heq : (η i : ℂ) * ⟪b i, v⟫_ℂ = (c : ℂ) * ⟪b i, v⟫_ℂ := by
    calc
      (η i : ℂ) * ⟪b i, v⟫_ℂ = ⟪(η i : ℂ) • b i, v⟫_ℂ := by
        rw [inner_smul_left, Complex.conj_ofReal]
      _ = ⟪likelihoodDiff ρ₁ ρ₀ τ (b i), v⟫_ℂ := by rw [← hbi]
      _ = ⟪b i, likelihoodDiff ρ₁ ρ₀ τ v⟫_ℂ := hD (b i) v
      _ = (c : ℂ) * ⟪b i, v⟫_ℂ := by rw [hv, inner_smul_right]
  have hη_eq : η i = c := Complex.ofReal_inj.mp (mul_right_cancel₀ hinner_ne heq)
  dsimp [η] at hη_eq
  rwa [hη_eq]

/-- Any eigenvector $v$ of $\rho_1 - \tau \rho_0$ with nonpositive real eigenvalue $c \le 0$ is
orthogonal to the positive spectral subspace and satisfies $P^*_\tau v = 0$. -/
theorem qlrtProjector_apply_of_eigenvector_nonpos {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ)
    {v : H} {c : ℝ} (hc : c ≤ 0)
    (hv : likelihoodDiff ρ₁ ρ₀ τ v = (c : ℂ) • v) :
    qlrtProjector hρ₁ hρ₀ τ v = 0 := by
  set hD := isSymmetric_likelihoodDiff hρ₁ hρ₀ τ
  set b := hD.eigenvectorBasis rfl
  set η := hD.eigenvalues rfl
  rw [qlrtProjector_def, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_apply_eq_zero_iff, qlrtSubspace_def, Submodule.mem_orthogonal']
  intro u hu
  rw [hD.mem_positiveSpectralSubspace_iff rfl] at hu
  rw [← b.sum_repr u, inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_smul_right]
  by_cases hri : b.repr u i = 0
  · simp [hri]
  · have hmem : i ∈ (b.toBasis.repr u).support := Finsupp.mem_support_iff.mpr hri
    have hpos : 0 < η i := hu i hmem
    have hne_c : (η i : ℂ) ≠ (c : ℂ) := fun h ↦ by
      have : η i = c := Complex.ofReal_inj.mp h
      linarith
    have hbi : likelihoodDiff ρ₁ ρ₀ τ (b i) = (η i : ℂ) • b i := hD.apply_eigenvectorBasis rfl i
    have heq : (η i : ℂ) * ⟪b i, v⟫_ℂ = (c : ℂ) * ⟪b i, v⟫_ℂ := by
      calc
        (η i : ℂ) * ⟪b i, v⟫_ℂ = ⟪(η i : ℂ) • b i, v⟫_ℂ := by
          rw [inner_smul_left, Complex.conj_ofReal]
        _ = ⟪likelihoodDiff ρ₁ ρ₀ τ (b i), v⟫_ℂ := by rw [← hbi]
        _ = ⟪b i, likelihoodDiff ρ₁ ρ₀ τ v⟫_ℂ := hD (b i) v
        _ = (c : ℂ) * ⟪b i, v⟫_ℂ := by rw [hv, inner_smul_right]
    have hsub : ((η i : ℂ) - (c : ℂ)) * ⟪b i, v⟫_ℂ = 0 := by linear_combination heq
    have hzero : ⟪b i, v⟫_ℂ = 0 :=
      (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne_c)
    have hzero_vb : ⟪v, b i⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hzero, map_zero]
    simp [hzero_vb]

end QLRTDefinition

section NeymanPearsonAndOptimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Quantum Neyman–Pearson / Helstrom Dominance Inequality (Proposition 1 proof,
`main.tex:307`): for any symmetric operators $\rho_1, \rho_0$, any threshold $\tau \in \mathbb{R}$,
and any quantum effect $P'$ ($0 \le P' \le \mathbf{1}$),
$$\tau \big(P_F(P^*_\tau) - P_F(P')\big) \le P_D(P^*_\tau) - P_D(P').$$ -/
theorem quantum_neyman_pearson_ineq {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ)
    {P' : H →ₗ[ℂ] H} (hP'₀ : P'.IsPositive) (hP'₁ : (1 - P').IsPositive) :
    τ * (falseAlarmRate ρ₀ (qlrtProjector hρ₁ hρ₀ τ) - falseAlarmRate ρ₀ P') ≤
      detectionRate ρ₁ (qlrtProjector hρ₁ hρ₀ τ) - detectionRate ρ₁ P' := by
  set hD := isSymmetric_likelihoodDiff hρ₁ hρ₀ τ
  set P_star := qlrtProjector hρ₁ hρ₀ τ
  set b := hD.eigenvectorBasis rfl
  set η := hD.eigenvalues rfl
  have htrace_nonneg :
      0 ≤ (LinearMap.trace ℂ H ((P_star - P') * likelihoodDiff ρ₁ ρ₀ τ)).re := by
    rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [mul_apply_eq_comp, hD.apply_eigenvectorBasis rfl i, map_smul, inner_smul_right]
    have hre :
        ((η i : ℂ) * ⟪b i, (P_star - P') (b i)⟫_ℂ).re =
          η i * (⟪b i, (P_star - P') (b i)⟫_ℂ).re := by
      simp [Complex.mul_re]
    change 0 ≤ ((η i : ℂ) * ⟪b i, (P_star - P') (b i)⟫_ℂ).re
    rw [hre]
    by_cases hpos : 0 < η i
    · have hPs : P_star (b i) = b i :=
        qlrtProjector_apply_eigenvectorBasis_of_pos hρ₁ hρ₀ τ i hpos
      have hsub : (P_star - P') (b i) = (1 - P') (b i) := by
        simp [LinearMap.sub_apply, hPs]
      rw [hsub]
      have hnonneg : 0 ≤ (⟪b i, (1 - P') (b i)⟫_ℂ).re := hP'₁.re_inner_nonneg_right (b i)
      exact mul_nonneg hpos.le hnonneg
    · push Not at hpos
      have hPs : P_star (b i) = 0 :=
        qlrtProjector_apply_eigenvectorBasis_of_nonpos hρ₁ hρ₀ τ i hpos
      have hsub : (P_star - P') (b i) = -(P' (b i)) := by
        simp [LinearMap.sub_apply, hPs]
      rw [hsub, inner_neg_right, Complex.neg_re]
      have hnonneg : 0 ≤ (⟪b i, P' (b i)⟫_ℂ).re := hP'₀.re_inner_nonneg_right (b i)
      nlinarith
  have hexpand :
      (LinearMap.trace ℂ H ((P_star - P') * likelihoodDiff ρ₁ ρ₀ τ)).re =
        (detectionRate ρ₁ P_star - detectionRate ρ₁ P') -
          τ * (falseAlarmRate ρ₀ P_star - falseAlarmRate ρ₀ P') := by
    rw [likelihoodDiff_def, mul_sub, sub_mul, sub_mul, map_sub, map_sub, map_sub]
    simp only [mul_smul_comm, map_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      detectionRate_def, falseAlarmRate_def]
    ring
  linarith

/-- Helstrom Bayes-risk optimality of $P^*_\tau$: for any symmetric operators $\rho_1, \rho_0$
and $\tau \in \mathbb{R}$, $P^*_\tau$ minimizes the linear Bayes risk
$\tau P_F(P) + (1 - P_D(P))$ over all quantum effects $0 \le P \le \mathbf{1}$. -/
theorem helstrom_bayes_risk_le {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ)
    {P' : H →ₗ[ℂ] H} (hP'₀ : P'.IsPositive) (hP'₁ : (1 - P').IsPositive) :
    τ * falseAlarmRate ρ₀ (qlrtProjector hρ₁ hρ₀ τ) +
        (1 - detectionRate ρ₁ (qlrtProjector hρ₁ hρ₀ τ)) ≤
      τ * falseAlarmRate ρ₀ P' + (1 - detectionRate ρ₁ P') := by
  linarith [quantum_neyman_pearson_ineq hρ₁ hρ₀ τ hP'₀ hP'₁]

/-- False-alarm dominance at matched detection rate: if $\tau > 0$ and a quantum test $P'$
achieves the same detection rate $P_D(P') = P_D(P^*_\tau)$, then $P^*_\tau$ achieves at most
the false alarm rate of $P'$: $P_F(P^*_\tau) \le P_F(P')$. -/
theorem qlrt_falseAlarmRate_le_of_detectionRate_eq {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) {τ : ℝ} (hτ : 0 < τ)
    {P' : H →ₗ[ℂ] H} (hP'₀ : P'.IsPositive) (hP'₁ : (1 - P').IsPositive)
    (hPD : detectionRate ρ₁ P' = detectionRate ρ₁ (qlrtProjector hρ₁ hρ₀ τ)) :
    falseAlarmRate ρ₀ (qlrtProjector hρ₁ hρ₀ τ) ≤ falseAlarmRate ρ₀ P' := by
  have hnp := quantum_neyman_pearson_ineq hρ₁ hρ₀ τ hP'₀ hP'₁
  rw [hPD, sub_self] at hnp
  nlinarith

omit [FiniteDimensional ℂ H] in
private lemma apply_eq_zero_of_isPositive_of_re_inner_eq_zero {T : H →ₗ[ℂ] H}
    (hT : T.IsPositive) (v : H) (hv : (⟪v, T v⟫_ℂ).re = 0) : T v = 0 := by
  by_contra hne
  set w := T v
  set a := (⟪w, T w⟫_ℂ).re
  have ha : 0 ≤ a := hT.re_inner_nonneg_right w
  have hvw : ⟪v, T w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hT.isSymmetric v w, Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K w
  have hwv : ⟪w, T v⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K w
  set t : ℝ := -(‖w‖ ^ 2) / (1 + a)
  have hexpand :
      (⟪v + (t : ℂ) • w, T (v + (t : ℂ) • w)⟫_ℂ).re = 2 * t * ‖w‖ ^ 2 + t ^ 2 * a := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      Complex.conj_ofReal, hvw, hwv]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hv' : (⟪v, T v⟫_ℂ).re = 0 := hv
    have ha' : (⟪w, T w⟫_ℂ).re = a := rfl
    rw [hv', ha']
    ring
  have hneg : 2 * t * ‖w‖ ^ 2 + t ^ 2 * a < 0 := by
    have hden : 1 + a ≠ 0 := by linarith
    have hcalc : 2 * t * ‖w‖ ^ 2 + t ^ 2 * a = -(‖w‖ ^ 4 * (2 + a)) / (1 + a) ^ 2 := by
      dsimp [t]
      field_simp [hden]
      ring
    rw [hcalc]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hne
    have hnum : 0 < ‖w‖ ^ 4 * (2 + a) := mul_pos (pow_pos hw_pos 4) (by linarith)
    have hden2 : 0 < (1 + a) ^ 2 := sq_pos_of_pos (by linarith)
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden2
  have hnonneg : 0 ≤ (⟪v + (t : ℂ) • w, T (v + (t : ℂ) • w)⟫_ℂ).re :=
    hT.re_inner_nonneg_right (v + (t : ℂ) • w)
  linarith

/-- Boundary false-alarm dominance at $\tau = 0$: for positive operators $\rho_1, \rho_0$, if a
quantum test $P'$ achieves the same detection rate $P_D(P') = P_D(P^*_0)$, then $P^*_0$ achieves
at most the false alarm rate of $P'$: $P_F(P^*_0) \le P_F(P')$. -/
theorem qlrt_falseAlarmRate_le_of_detectionRate_eq_zero {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsPositive) (hρ₀ : ρ₀.IsPositive)
    {P' : H →ₗ[ℂ] H} (hP'₀ : P'.IsPositive) (hP'₁ : (1 - P').IsPositive)
    (hPD : detectionRate ρ₁ P' =
      detectionRate ρ₁ (qlrtProjector hρ₁.isSymmetric hρ₀.isSymmetric 0)) :
    falseAlarmRate ρ₀ (qlrtProjector hρ₁.isSymmetric hρ₀.isSymmetric 0) ≤
      falseAlarmRate ρ₀ P' := by
  set hD := isSymmetric_likelihoodDiff hρ₁.isSymmetric hρ₀.isSymmetric 0
  set P_star := qlrtProjector hρ₁.isSymmetric hρ₀.isSymmetric 0
  set b := hD.eigenvectorBasis rfl
  set η := hD.eigenvalues rfl
  have hD_eq : likelihoodDiff ρ₁ ρ₀ 0 = ρ₁ := by
    simp [likelihoodDiff_def]
  have hη_nonneg : ∀ i, 0 ≤ η i := by
    intro i
    have hre : 0 ≤ (⟪b i, likelihoodDiff ρ₁ ρ₀ 0 (b i)⟫_ℂ).re := by
      rw [hD_eq]
      exact hρ₁.re_inner_nonneg_right (b i)
    rw [hD.apply_eigenvectorBasis rfl i, inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal i i] at hre
    simpa using hre
  have hsum_zero : ∑ i, η i * (⟪b i, (P_star - P') (b i)⟫_ℂ).re = 0 := by
    have htr0 :
        (LinearMap.trace ℂ H ((P_star - P') * likelihoodDiff ρ₁ ρ₀ 0)).re = 0 := by
      rw [hD_eq, sub_mul, map_sub, Complex.sub_re, ← detectionRate_def, ← detectionRate_def]
      linarith [hPD]
    rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum] at htr0
    rw [← htr0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_apply_eq_comp, hD.apply_eigenvectorBasis rfl i, map_smul, inner_smul_right]
    simp [Complex.mul_re]
    rfl
  have hterm_nonneg :
      ∀ i ∈ Finset.univ, 0 ≤ η i * (⟪b i, (P_star - P') (b i)⟫_ℂ).re := by
    intro i _
    by_cases hpos : 0 < η i
    · have hPs : P_star (b i) = b i :=
        qlrtProjector_apply_eigenvectorBasis_of_pos hρ₁.isSymmetric hρ₀.isSymmetric 0 i hpos
      have hsub : (P_star - P') (b i) = (1 - P') (b i) := by
        simp [LinearMap.sub_apply, hPs]
      rw [hsub]
      exact mul_nonneg hpos.le (hP'₁.re_inner_nonneg_right (b i))
    · push Not at hpos
      have hη0 : η i = 0 := le_antisymm hpos (hη_nonneg i)
      simp [hη0]
  have hterm_zero :
      ∀ i ∈ Finset.univ, η i * (⟪b i, (P_star - P') (b i)⟫_ℂ).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
  have hP'_basis : ∀ i, 0 < η i → P' (b i) = b i := by
    intro i hpos
    have h0 := hterm_zero i (Finset.mem_univ i)
    have hre0 : (⟪b i, (P_star - P') (b i)⟫_ℂ).re = 0 :=
      (mul_eq_zero.mp h0).resolve_left hpos.ne'
    have hPs : P_star (b i) = b i :=
      qlrtProjector_apply_eigenvectorBasis_of_pos hρ₁.isSymmetric hρ₀.isSymmetric 0 i hpos
    have hsub : (P_star - P') (b i) = (1 - P') (b i) := by
      simp [LinearMap.sub_apply, hPs]
    rw [hsub] at hre0
    have hzero := apply_eq_zero_of_isPositive_of_re_inner_eq_zero hP'₁ (b i) hre0
    rw [LinearMap.sub_apply, sub_eq_zero] at hzero
    exact hzero.symm
  have hP'_subspace :
      ∀ u ∈ qlrtSubspace hρ₁.isSymmetric hρ₀.isSymmetric 0, P' u = u := by
    intro u hu
    rw [qlrtSubspace_def, hD.mem_positiveSpectralSubspace_iff rfl] at hu
    conv_lhs => rw [← b.sum_repr u]
    conv_rhs => rw [← b.sum_repr u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    by_cases hri : b.repr u i = 0
    · simp [hri]
    · have hmem : i ∈ (b.toBasis.repr u).support := Finsupp.mem_support_iff.mpr hri
      rw [hP'_basis i (hu i hmem)]
  have hP'_Pstar : ∀ x : H, P' (P_star x) = P_star x := fun x ↦
    hP'_subspace (P_star x)
      (Submodule.starProjection_apply_mem (qlrtSubspace hρ₁.isSymmetric hρ₀.isSymmetric 0) x)
  have hPstar_idem : ∀ x : H, P_star (P_star x) = P_star x := fun x ↦
    Submodule.starProjection_eq_self_iff.mpr
      (Submodule.starProjection_apply_mem (qlrtSubspace hρ₁.isSymmetric hρ₀.isSymmetric 0) x)
  have hPstar_pos := isPositive_qlrtProjector hρ₁.isSymmetric hρ₀.isSymmetric 0
  have hPstar_sym : P_star.IsSymmetric := hPstar_pos.isSymmetric
  have hdiff_sym : (P' - P_star).IsSymmetric := fun u v ↦ by
    simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right]
    rw [hP'₀.isSymmetric u v, hPstar_sym u v]
  have hdiff_pos : (P' - P_star).IsPositive := by
    refine ⟨hdiff_sym, fun x ↦ ?_⟩
    set y := P_star x
    set z := x - P_star x
    have hyz : x = y + z := by simp [y, z]
    have hPstar_z : P_star z = 0 := by
      simp [z, map_sub, hPstar_idem x]
    have hinner_yz : ⟪y, z⟫_ℂ = 0 := by
      change ⟪P_star x, z⟫_ℂ = 0
      rw [hPstar_pos.isSymmetric x z, hPstar_z, inner_zero_right]
    have hinner_yP'z : ⟪y, P' z⟫_ℂ = 0 := by
      rw [← hP'₀.isSymmetric y z, hP'_Pstar x, hinner_yz]
    have hdiff_x : (P' - P_star) x = P' z := by
      rw [LinearMap.sub_apply, show x = y + z from hyz, map_add, map_add,
        hP'_Pstar x, hPstar_idem x, hPstar_z]
      change y + P' z - (y + 0) = P' z
      abel
    have hinner_x : ⟪x, P' z⟫_ℂ = ⟪z, P' z⟫_ℂ := by
      conv_lhs => rw [hyz]
      rw [inner_add_left, hinner_yP'z, zero_add]
    rw [hdiff_sym x x, hdiff_x, hinner_x]
    exact hP'₀.re_inner_nonneg_right z
  have htr_nonneg := QuantumInformation.re_trace_mul_nonneg_of_isPositive hdiff_pos hρ₀
  rw [sub_mul, map_sub, Complex.sub_re] at htr_nonneg
  rw [falseAlarmRate_def, falseAlarmRate_def]
  linarith

/-- False-alarm dominance at matched detection rate for all $\tau \ge 0$: for positive operators
$\rho_1, \rho_0$ and threshold $\tau \ge 0$, if a quantum test $P'$ achieves
$P_D(P') = P_D(P^*_\tau)$, then $P_F(P^*_\tau) \le P_F(P')$. -/
theorem qlrt_falseAlarmRate_le_of_detectionRate_eq_of_nonneg {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsPositive) (hρ₀ : ρ₀.IsPositive) {τ : ℝ} (hτ : 0 ≤ τ)
    {P' : H →ₗ[ℂ] H} (hP'₀ : P'.IsPositive) (hP'₁ : (1 - P').IsPositive)
    (hPD : detectionRate ρ₁ P' =
      detectionRate ρ₁ (qlrtProjector hρ₁.isSymmetric hρ₀.isSymmetric τ)) :
    falseAlarmRate ρ₀ (qlrtProjector hρ₁.isSymmetric hρ₀.isSymmetric τ) ≤
      falseAlarmRate ρ₀ P' := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · exact qlrt_falseAlarmRate_le_of_detectionRate_eq_zero hρ₁ hρ₀ hP'₀ hP'₁ hPD
  · exact qlrt_falseAlarmRate_le_of_detectionRate_eq
      hρ₁.isSymmetric hρ₀.isSymmetric hτ_pos hP'₀ hP'₁ hPD

/-- Sharp repaired Proposition 1: for density operators
$\rho_0, \rho_1$, valid prior $(p_0, p_1)$, positive normalizing evidence at $|\Phi\rangle$,
correct-decision rewards $u_{00}, u_{11} < 0$, error costs $u_{01}, u_{10} > 0$, any increasing
probability weighting function $w$ on $[0, 1]$, and any threshold $\tau \ge 0$, the QLRT projector
$P^*_\tau$ achieves at most the weighted risk of every quantum test $P'$ ($0 \le P' \le \mathbf{1}$)
having the same detection rate $P_D(P') = P_D(P^*_\tau)$. -/
theorem qlrt_optimal_matched_detection
    {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : QuantumInformation.IsDensityOperator ρ₁)
    (hρ₀ : QuantumInformation.IsDensityOperator ρ₀)
    {w : ℝ → ℝ} (hw : MonotoneOn w (Set.Icc 0 1))
    {u₀₀ u₀₁ u₁₀ u₁₁ : ℝ} (hu₀₀ : u₀₀ < 0) (hu₁₁ : u₁₁ < 0) (hu₀₁ : 0 < u₀₁) (hu₁₀ : 0 < u₁₀)
    {p₀ p₁ : ℝ} (hp : IsValidPrior p₀ p₁) {Φ : H}
    (hden : 0 < p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re + p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re)
    {τ : ℝ} (hτ : 0 ≤ τ)
    {P' : H →ₗ[ℂ] H} (hP'₀ : P'.IsPositive) (hP'₁ : (1 - P').IsPositive)
    (hPD : detectionRate ρ₁ P' =
      detectionRate ρ₁ (qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric τ)) :
    humanWeightedRisk w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀
        (qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric τ) p₀ p₁ Φ ≤
      humanWeightedRisk w u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P' p₀ p₁ Φ := by
  set h₁ := hρ₁.isPositive.isSymmetric
  set h₀ := hρ₀.isPositive.isSymmetric
  set P_star := qlrtProjector h₁ h₀ τ
  have hPF : falseAlarmRate ρ₀ P_star ≤ falseAlarmRate ρ₀ P' :=
    qlrt_falseAlarmRate_le_of_detectionRate_eq_of_nonneg
      hρ₁.isPositive hρ₀.isPositive hτ hP'₀ hP'₁ hPD
  refine humanWeightedRisk_mono hw hu₀₀ hu₁₁ hu₀₁ hu₁₀ ?_ ?_ ?_ ?_ ?_ ?_ hPF (le_of_eq hPD)
  · exact ⟨posteriorNormal_nonneg hρ₀.isPositive hρ₁.isPositive hp.p₀_nonneg hp.p₁_nonneg Φ,
      posteriorNormal_le_one hρ₀.isPositive hρ₁.isPositive hp.p₀_nonneg hp.p₁_nonneg Φ hden⟩
  · exact ⟨posteriorAbnormal_nonneg hρ₀.isPositive hρ₁.isPositive hp.p₀_nonneg hp.p₁_nonneg Φ,
      posteriorAbnormal_le_one hρ₀.isPositive hρ₁.isPositive hp.p₀_nonneg hp.p₁_nonneg Φ hden⟩
  · exact falseAlarmRate_mem_Icc hρ₀
      (isPositive_qlrtProjector h₁ h₀ τ) (isPositive_one_sub_qlrtProjector h₁ h₀ τ)
  · exact falseAlarmRate_mem_Icc hρ₀ hP'₀ hP'₁
  · exact detectionRate_mem_Icc hρ₁
      (isPositive_qlrtProjector h₁ h₀ τ) (isPositive_one_sub_qlrtProjector h₁ h₀ τ)
  · exact detectionRate_mem_Icc hρ₁ hP'₀ hP'₁

/-- Specialization of `qlrt_optimal_matched_detection` to the power weighting function
$w(z; \epsilon) = z^\epsilon$ for every $\epsilon > 0$ and
$\tau \ge 0$. -/
theorem qlrt_optimal_power_weight
    {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : QuantumInformation.IsDensityOperator ρ₁)
    (hρ₀ : QuantumInformation.IsDensityOperator ρ₀)
    {ε : ℝ} (hε : 0 < ε)
    {u₀₀ u₀₁ u₁₀ u₁₁ : ℝ} (hu₀₀ : u₀₀ < 0) (hu₁₁ : u₁₁ < 0) (hu₀₁ : 0 < u₀₁) (hu₁₀ : 0 < u₁₀)
    {p₀ p₁ : ℝ} (hp : IsValidPrior p₀ p₁) {Φ : H}
    (hden : 0 < p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re + p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re)
    {τ : ℝ} (hτ : 0 ≤ τ)
    {P' : H →ₗ[ℂ] H} (hP'₀ : P'.IsPositive) (hP'₁ : (1 - P').IsPositive)
    (hPD : detectionRate ρ₁ P' =
      detectionRate ρ₁ (qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric τ)) :
    humanWeightedRisk (prospectWeight ε) u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀
        (qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric τ) p₀ p₁ Φ ≤
      humanWeightedRisk (prospectWeight ε) u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P' p₀ p₁ Φ :=
  qlrt_optimal_matched_detection hρ₁ hρ₀ (monotoneOn_prospectWeight hε)
    hu₀₀ hu₁₁ hu₀₁ hu₁₀ hp hden hτ hP'₀ hP'₁ hPD

/-- Bayes-optimal linear-weight likelihood-ratio threshold
$\tau^* = \frac{p_0 \mathrm{Re}\langle\Phi, \rho_0 \Phi\rangle (u_{01} - u_{00})}
{p_1 \mathrm{Re}\langle\Phi, \rho_1 \Phi\rangle (u_{10} - u_{11})}$. -/
@[expose] noncomputable def linearOptimalThreshold {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u₀₀ u₀₁ u₁₀ u₁₁ : ℝ) (ρ₁ ρ₀ : E →ₗ[ℂ] E)
    (p₀ p₁ : ℝ) (Φ : E) : ℝ :=
  (p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re * (u₀₁ - u₀₀)) /
    (p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re * (u₁₀ - u₁₁))

/-- Unfolding identity for `linearOptimalThreshold`. -/
lemma linearOptimalThreshold_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u₀₀ u₀₁ u₁₀ u₁₁ : ℝ) (ρ₁ ρ₀ : E →ₗ[ℂ] E)
    (p₀ p₁ : ℝ) (Φ : E) :
    linearOptimalThreshold u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ p₀ p₁ Φ =
      (p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re * (u₀₁ - u₀₀)) /
        (p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re * (u₁₀ - u₁₁)) := (rfl)

/-- Global optimality of QLRT under linear probability weighting ($\epsilon = 1$, $w(z) = z$):
at the Bayes likelihood-ratio threshold `linearOptimalThreshold`,
the QLRT projector $P^*_{\tau^*}$ minimizes `humanWeightedRisk id` over all quantum effects
$0 \le P' \le \mathbf{1}$ unconditionally (without requiring matched detection rates). -/
theorem qlrt_optimal_linear_weight
    {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : QuantumInformation.IsDensityOperator ρ₁)
    (hρ₀ : QuantumInformation.IsDensityOperator ρ₀)
    {u₀₀ u₀₁ u₁₀ u₁₁ : ℝ} (hu₀₀ : u₀₀ < 0) (hu₁₁ : u₁₁ < 0) (hu₀₁ : 0 < u₀₁) (hu₁₀ : 0 < u₁₀)
    {p₀ p₁ : ℝ} (hp : IsValidPrior p₀ p₁) {Φ : H}
    (hpos₁ : 0 < p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re)
    {P' : H →ₗ[ℂ] H} (hP'₀ : P'.IsPositive) (hP'₁ : (1 - P').IsPositive) :
    humanWeightedRisk id u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀
        (qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric
          (linearOptimalThreshold u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ p₀ p₁ Φ))
        p₀ p₁ Φ ≤
      humanWeightedRisk id u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ P' p₀ p₁ Φ := by
  set τ := linearOptimalThreshold u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ p₀ p₁ Φ
  set h₁ := hρ₁.isPositive.isSymmetric
  set h₀ := hρ₀.isPositive.isSymmetric
  set P_star := qlrtProjector h₁ h₀ τ
  set e₀ := p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re
  set e₁ := p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re
  have he₀ : 0 ≤ e₀ := mul_nonneg hp.p₀_nonneg (hρ₀.isPositive.re_inner_nonneg_right Φ)
  have hden : 0 < e₀ + e₁ := by linarith
  have hdiff₀ : 0 < u₀₁ - u₀₀ := by linarith
  have hdiff₁ : 0 < u₁₀ - u₁₁ := by linarith
  have hnp := quantum_neyman_pearson_ineq h₁ h₀ τ hP'₀ hP'₁
  set q₀ := posteriorNormal ρ₀ ρ₁ p₀ p₁ Φ
  set q₁ := posteriorAbnormal ρ₀ ρ₁ p₀ p₁ Φ
  have hq₁ : 0 < q₁ := by
    dsimp [q₁]
    rw [posteriorAbnormal_def]
    exact div_pos hpos₁ hden
  have hcoeff : 0 < q₁ * (u₁₀ - u₁₁) := mul_pos hq₁ hdiff₁
  have hrel : τ * (q₁ * (u₁₀ - u₁₁)) = q₀ * (u₀₁ - u₀₀) := by
    dsimp [τ, q₀, q₁]
    rw [linearOptimalThreshold_def, posteriorNormal_def, posteriorAbnormal_def]
    have he₁_ne : e₁ ≠ 0 := hpos₁.ne'
    have hden_ne : e₀ + e₁ ≠ 0 := hden.ne'
    have hd₁_ne : u₁₀ - u₁₁ ≠ 0 := hdiff₁.ne'
    change (e₀ * (u₀₁ - u₀₀)) / (e₁ * (u₁₀ - u₁₁)) * (e₁ / (e₀ + e₁) * (u₁₀ - u₁₁)) =
      e₀ / (e₀ + e₁) * (u₀₁ - u₀₀)
    field_simp [he₁_ne, hden_ne, hd₁_ne]
  have hmul :
      (τ * (falseAlarmRate ρ₀ P_star - falseAlarmRate ρ₀ P')) * (q₁ * (u₁₀ - u₁₁)) ≤
        (detectionRate ρ₁ P_star - detectionRate ρ₁ P') * (q₁ * (u₁₀ - u₁₁)) :=
    mul_le_mul_of_nonneg_right hnp hcoeff.le
  have hmul' :
      q₀ * (u₀₁ - u₀₀) * (falseAlarmRate ρ₀ P_star - falseAlarmRate ρ₀ P') ≤
        q₁ * (u₁₀ - u₁₁) * (detectionRate ρ₁ P_star - detectionRate ρ₁ P') := by
    calc
      q₀ * (u₀₁ - u₀₀) * (falseAlarmRate ρ₀ P_star - falseAlarmRate ρ₀ P')
          = (τ * (q₁ * (u₁₀ - u₁₁))) * (falseAlarmRate ρ₀ P_star - falseAlarmRate ρ₀ P') := by
            rw [hrel]
      _ = (τ * (falseAlarmRate ρ₀ P_star - falseAlarmRate ρ₀ P')) * (q₁ * (u₁₀ - u₁₁)) := by ring
      _ ≤ (detectionRate ρ₁ P_star - detectionRate ρ₁ P') * (q₁ * (u₁₀ - u₁₁)) := hmul
      _ = q₁ * (u₁₀ - u₁₁) * (detectionRate ρ₁ P_star - detectionRate ρ₁ P') := by ring
  simp only [humanWeightedRisk_def, id_eq]
  change q₀ * falseAlarmRate ρ₀ P_star * u₀₁ + q₁ * detectionRate ρ₁ P_star * u₁₁ +
      q₀ * (1 - falseAlarmRate ρ₀ P_star) * u₀₀ + q₁ * (1 - detectionRate ρ₁ P_star) * u₁₀ ≤
    q₀ * falseAlarmRate ρ₀ P' * u₀₁ + q₁ * detectionRate ρ₁ P' * u₁₁ +
      q₀ * (1 - falseAlarmRate ρ₀ P') * u₀₀ + q₁ * (1 - detectionRate ρ₁ P') * u₁₀
  linarith

/-- Receiver optimality of $P^*_{\tau^*}$ under linear probability weighting ($\epsilon = 1$)
packaged as `IsOptimalReceiverMeasurement`. -/
theorem isOptimalReceiverMeasurement_qlrtProjector_linear
    {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : QuantumInformation.IsDensityOperator ρ₁)
    (hρ₀ : QuantumInformation.IsDensityOperator ρ₀)
    {u₀₀ u₀₁ u₁₀ u₁₁ : ℝ} (hu₀₀ : u₀₀ < 0) (hu₁₁ : u₁₁ < 0) (hu₀₁ : 0 < u₀₁) (hu₁₀ : 0 < u₁₀)
    {p₀ p₁ : ℝ} (hp : IsValidPrior p₀ p₁) {Φ : H}
    (hpos₁ : 0 < p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re) :
    IsOptimalReceiverMeasurement id u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀
      (qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric
        (linearOptimalThreshold u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ p₀ p₁ Φ))
      p₀ p₁ Φ := by
  have he₀ : 0 ≤ p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re :=
    mul_nonneg hp.p₀_nonneg (hρ₀.isPositive.re_inner_nonneg_right Φ)
  exact ⟨by linarith, isPositive_qlrtProjector _ _ _, isPositive_one_sub_qlrtProjector _ _ _,
    fun P hP₀ hP₁ ↦ qlrt_optimal_linear_weight hρ₁ hρ₀ hu₀₀ hu₁₁ hu₀₁ hu₁₀ hp hpos₁ hP₀ hP₁⟩

/-- Specialization of `isOptimalReceiverMeasurement_qlrtProjector_linear` written directly with
the paper's weighting function `prospectWeight 1` ($w(z; 1) = z^1$). -/
theorem isOptimalReceiverMeasurement_qlrtProjector_prospectWeight_one
    {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : QuantumInformation.IsDensityOperator ρ₁)
    (hρ₀ : QuantumInformation.IsDensityOperator ρ₀)
    {u₀₀ u₀₁ u₁₀ u₁₁ : ℝ} (hu₀₀ : u₀₀ < 0) (hu₁₁ : u₁₁ < 0) (hu₀₁ : 0 < u₀₁) (hu₁₀ : 0 < u₁₀)
    {p₀ p₁ : ℝ} (hp : IsValidPrior p₀ p₁) {Φ : H}
    (hpos₁ : 0 < p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re) :
    IsOptimalReceiverMeasurement (prospectWeight 1) u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀
      (qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric
        (linearOptimalThreshold u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ p₀ p₁ Φ))
      p₀ p₁ Φ := by
  rw [prospectWeight_one_eq_id]
  exact isOptimalReceiverMeasurement_qlrtProjector_linear
    hρ₁ hρ₀ hu₀₀ hu₁₁ hu₀₁ hu₁₀ hp hpos₁

/-- Boundary receiver optimality under linear probability weighting ($\epsilon = 1$) when the
abnormal evidence vanishes ($p_1 \mathrm{Re}\langle\Phi, \rho_1 \Phi\rangle = 0$) and the normal
evidence is positive ($p_0 \mathrm{Re}\langle\Phi, \rho_0 \Phi\rangle > 0$): the zero projector
$P^* = 0$ achieves `IsOptimalReceiverMeasurement`. -/
theorem isOptimalReceiverMeasurement_zero_linear
    {ρ₁ ρ₀ : H →ₗ[ℂ] H} (hρ₀ : ρ₀.IsPositive)
    {u₀₀ u₀₁ u₁₀ u₁₁ : ℝ} (hu₀₀ : u₀₀ < 0) (hu₀₁ : 0 < u₀₁)
    {p₀ p₁ : ℝ} {Φ : H}
    (hzero₁ : p₁ * (⟪Φ, ρ₁ Φ⟫_ℂ).re = 0)
    (hpos₀ : 0 < p₀ * (⟪Φ, ρ₀ Φ⟫_ℂ).re) :
    IsOptimalReceiverMeasurement id u₀₀ u₀₁ u₁₀ u₁₁ ρ₁ ρ₀ 0 p₀ p₁ Φ := by
  refine ⟨by linarith, LinearMap.isPositive_zero, ?_, fun P hP₀ _ ↦ ?_⟩
  · simpa only [sub_zero] using LinearMap.isPositive_one
  · have hq₀ : posteriorNormal ρ₀ ρ₁ p₀ p₁ Φ = 1 := by
      rw [posteriorNormal_def, hzero₁, add_zero, div_self hpos₀.ne']
    have hq₁ : posteriorAbnormal ρ₀ ρ₁ p₀ p₁ Φ = 0 := by
      rw [posteriorAbnormal_def, hzero₁, zero_div]
    have hPF0 : falseAlarmRate ρ₀ 0 = 0 := by
      simp [falseAlarmRate_def]
    have hPF_nonneg : 0 ≤ falseAlarmRate ρ₀ P := by
      rw [falseAlarmRate_def]
      exact QuantumInformation.re_trace_mul_nonneg_of_isPositive hP₀ hρ₀
    simp only [humanWeightedRisk_def, id_eq, hq₀, hq₁, hPF0]
    nlinarith

/-- ROC false-alarm threshold monotonicity: for symmetric operators $\rho_1, \rho_0$, the QLRT
false-alarm rate $\tau \mapsto P_F(P^*_\tau)$ is antitone on $\mathbb{R}$. -/
theorem antitone_falseAlarmRate_qlrtProjector {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) :
    Antitone fun τ : ℝ ↦ falseAlarmRate ρ₀ (qlrtProjector hρ₁ hρ₀ τ) := by
  intro τ₁ τ₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hnp₁ := quantum_neyman_pearson_ineq hρ₁ hρ₀ τ₁
      (isPositive_qlrtProjector hρ₁ hρ₀ τ₂) (isPositive_one_sub_qlrtProjector hρ₁ hρ₀ τ₂)
    have hnp₂ := quantum_neyman_pearson_ineq hρ₁ hρ₀ τ₂
      (isPositive_qlrtProjector hρ₁ hρ₀ τ₁) (isPositive_one_sub_qlrtProjector hρ₁ hρ₀ τ₁)
    nlinarith

/-- ROC detection-rate threshold monotonicity: for symmetric operators $\rho_1, \rho_0$, the QLRT
detection rate $\tau \mapsto P_D(P^*_\tau)$ is antitone on $[0, \infty)$. -/
theorem antitoneOn_detectionRate_qlrtProjector {ρ₁ ρ₀ : H →ₗ[ℂ] H}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) :
    AntitoneOn (fun τ : ℝ ↦ detectionRate ρ₁ (qlrtProjector hρ₁ hρ₀ τ)) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ _ hle
  have hPF : falseAlarmRate ρ₀ (qlrtProjector hρ₁ hρ₀ τ₂) ≤
      falseAlarmRate ρ₀ (qlrtProjector hρ₁ hρ₀ τ₁) :=
    antitone_falseAlarmRate_qlrtProjector hρ₁ hρ₀ hle
  have hnp₁ := quantum_neyman_pearson_ineq hρ₁ hρ₀ τ₁
    (isPositive_qlrtProjector hρ₁ hρ₀ τ₂) (isPositive_one_sub_qlrtProjector hρ₁ hρ₀ τ₂)
  have hτ₁_nn : 0 ≤ τ₁ := hτ₁
  nlinarith

end NeymanPearsonAndOptimality

end Papers.arxiv_2303_11566
