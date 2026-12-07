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

public import Papers.arxiv_2303_11566.QLRT
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Bayesian Persuasion Equilibrium Witnesses and Gaussian Prospect States

This module completes the formalization of Hu and Zhu (`arXiv:2303.11566v2`) by providing:

1. Non-degenerate joint-hypothesis witnesses for linear-weight QLRT receiver optimality
   (`exists_isOptimalReceiverMeasurement_linear_witness`, exercising
   `isOptimalReceiverMeasurement_qlrtProjector_linear` and `qlrt_optimal_linear_weight`) and
   power-weight matched-detection QLRT optimality (`exists_qlrt_optimal_power_weight_witness`,
   exercising `qlrt_optimal_power_weight` with `ε = 1 / 2`, `τ = 1`, `ρ₁ ≠ ρ₀`, and a distinct
   matched-detection effect `P' ≠ qlrtProjector`).
2. A non-degenerate Stackelberg Bayesian persuasion equilibrium witness
   (`exists_isBayesianPersuasionSolution_witness`) satisfying `IsBayesianPersuasionSolution` on
   $\mathbb{C}^2$.
3. Continuous-signal Gaussian probability density (`isProbDensity_gaussianPDFReal`), the
   resulting Gaussian mixed prospect density operator
   (`isDensityOperator_gaussianMixedProspectState`), and a non-degenerate joint-hypothesis
   witness (`exists_gaussianMixedProspectState_witness`, `main.tex:365-368`, Figure 3).

## Main declarations

- `exists_isOptimalReceiverMeasurement_linear_witness`: $\mathbb{C}^2$ witness with
  `ρ₁ ≠ ρ₀` for `qlrt_optimal_linear_weight` and
  `isOptimalReceiverMeasurement_qlrtProjector_linear`.
- `exists_qlrt_optimal_power_weight_witness`: $\mathbb{C}^3$ witness with `ε = 1 / 2`, `τ = 1`,
  `ρ₁ ≠ ρ₀`, and `P' ≠ qlrtProjector` for `qlrt_optimal_power_weight`.
- `exists_isBayesianPersuasionSolution_witness`: $\mathbb{C}^2$ Stackelberg equilibrium witness
  for `IsBayesianPersuasionSolution`.
- `isProbDensity_gaussianPDFReal`, `isDensityOperator_gaussianMixedProspectState`,
  `exists_gaussianMixedProspectState_witness`: Gaussian PDF, continuous-signal mixed prospect
  density operator, and non-degenerate `ρ₁ ≠ ρ₀` witness.
-/

public section

namespace Papers.arxiv_2303_11566

open scoped InnerProductSpace ComplexOrder TensorProduct NNReal

section PrivateHelpers

private lemma isPositive_smul_rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {c : ℝ} (hc : 0 ≤ c) (u : H) :
    ((c : ℂ) • (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H)).IsPositive := by
  have hr : (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (InnerProductSpace.isPositive_rankOne_self u)
  refine (LinearMap.isPositive_iff _).mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      hr.isSymmetric x y]
  · simp only [LinearMap.smul_apply, inner_smul_left, Complex.conj_ofReal]
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hc, rfl⟩) (hr.inner_nonneg_left x)

private lemma isPositive_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →ₗ[ℂ] H} (hA : A.IsPositive) (hB : B.IsPositive) : (A + B).IsPositive := by
  refine (LinearMap.isPositive_iff _).mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [LinearMap.add_apply, inner_add_left, inner_add_right,
      hA.isSymmetric x y, hB.isSymmetric x y]
  · simp only [LinearMap.add_apply, inner_add_left]
    exact add_nonneg (hA.inner_nonneg_left x) (hB.inner_nonneg_left x)

private lemma isDensityOperator_convex2 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hsum : c₀ + c₁ = 1)
    {u₀ u₁ : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) :
    QuantumInformation.IsDensityOperator
      ((c₀ : ℂ) • (InnerProductSpace.rankOne ℂ u₀ u₀ : H →ₗ[ℂ] H) +
        (c₁ : ℂ) • (InnerProductSpace.rankOne ℂ u₁ u₁ : H →ₗ[ℂ] H)) := by
  rw [QuantumInformation.isDensityOperator_iff]
  refine ⟨isPositive_add (isPositive_smul_rankOne hc₀ u₀) (isPositive_smul_rankOne hc₁ u₁), ?_⟩
  rw [map_add, map_smul, map_smul, QuantumInformation.trace_rankOne_self_eq_norm_sq,
    QuantumInformation.trace_rankOne_self_eq_norm_sq, hu₀, hu₁]
  simp only [Complex.ofReal_one, one_pow, smul_eq_mul, mul_one]
  exact_mod_cast hsum

private lemma isDensityOperator_convex3 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {c₀ c₁ c₂ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsum : c₀ + c₁ + c₂ = 1) {u₀ u₁ u₂ : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (hu₂ : ‖u₂‖ = 1) :
    QuantumInformation.IsDensityOperator
      ((c₀ : ℂ) • (InnerProductSpace.rankOne ℂ u₀ u₀ : H →ₗ[ℂ] H) +
        (c₁ : ℂ) • (InnerProductSpace.rankOne ℂ u₁ u₁ : H →ₗ[ℂ] H) +
        (c₂ : ℂ) • (InnerProductSpace.rankOne ℂ u₂ u₂ : H →ₗ[ℂ] H)) := by
  rw [QuantumInformation.isDensityOperator_iff]
  refine ⟨isPositive_add (isPositive_add (isPositive_smul_rankOne hc₀ u₀)
    (isPositive_smul_rankOne hc₁ u₁)) (isPositive_smul_rankOne hc₂ u₂), ?_⟩
  rw [map_add, map_add, map_smul, map_smul, map_smul,
    QuantumInformation.trace_rankOne_self_eq_norm_sq,
    QuantumInformation.trace_rankOne_self_eq_norm_sq,
    QuantumInformation.trace_rankOne_self_eq_norm_sq, hu₀, hu₁, hu₂]
  simp only [Complex.ofReal_one, one_pow, smul_eq_mul, mul_one]
  exact_mod_cast hsum

private abbrev Qubit2 := EuclideanSpace ℂ (Fin 2)

private noncomputable def e2 (i : Fin 2) : Qubit2 := EuclideanSpace.single i (1 : ℂ)

private lemma inner_e2 (i j : Fin 2) : ⟪e2 i, e2 j⟫_ℂ = if i = j then 1 else 0 := by
  simp [e2, EuclideanSpace.inner_single_left, PiLp.single_apply]

private lemma inner_e2_self (i : Fin 2) : ⟪e2 i, e2 i⟫_ℂ = 1 := by
  rw [inner_e2]
  simp

private lemma norm_e2 (i : Fin 2) : ‖e2 i‖ = 1 := by
  have h : ‖e2 i‖ ^ 2 = 1 := by
    rw [← Complex.ofReal_inj]
    push_cast
    change (RCLike.ofReal ‖e2 i‖) ^ 2 = 1
    rw [← inner_self_eq_norm_sq_to_K, inner_e2_self]
  nlinarith [norm_nonneg (e2 i)]

private noncomputable def rankOne2 (v : Qubit2) : Qubit2 →ₗ[ℂ] Qubit2 :=
  (InnerProductSpace.rankOne ℂ v v : Qubit2 →ₗ[ℂ] Qubit2)

private lemma rankOne2_apply (v x : Qubit2) : rankOne2 v x = ⟪v, x⟫_ℂ • v := rfl

private lemma isPositive_rankOne2 (v : Qubit2) : (rankOne2 v).IsPositive :=
  (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
    (InnerProductSpace.isPositive_rankOne_self v)

private lemma isStarProjection_rankOne2 {v : Qubit2} (hv : ‖v‖ = 1) :
    IsStarProjection (rankOne2 v) := by
  rw [LinearMap.isStarProjection_iff_isSymmetricProjection]
  refine ⟨?_, (isPositive_rankOne2 v).isSymmetric⟩
  have hv1 : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  ext x
  simp only [mul_apply_eq_comp, rankOne2_apply, inner_smul_right, hv1, mul_one]

private abbrev Qutrit3 := EuclideanSpace ℂ (Fin 3)

private noncomputable def e3 (i : Fin 3) : Qutrit3 := EuclideanSpace.single i (1 : ℂ)

private lemma inner_e3 (i j : Fin 3) : ⟪e3 i, e3 j⟫_ℂ = if i = j then 1 else 0 := by
  simp [e3, EuclideanSpace.inner_single_left, PiLp.single_apply]

private lemma inner_e3_self (i : Fin 3) : ⟪e3 i, e3 i⟫_ℂ = 1 := by
  rw [inner_e3]
  simp

private lemma inner_e3_eq_zero {i j : Fin 3} (hij : i ≠ j) : ⟪e3 i, e3 j⟫_ℂ = 0 := by
  simp [inner_e3, hij]

private lemma norm_e3 (i : Fin 3) : ‖e3 i‖ = 1 := by
  have h : ‖e3 i‖ ^ 2 = 1 := by
    rw [← Complex.ofReal_inj]
    push_cast
    change (RCLike.ofReal ‖e3 i‖) ^ 2 = 1
    rw [← inner_self_eq_norm_sq_to_K, inner_e3_self]
  nlinarith [norm_nonneg (e3 i)]

private lemma qutrit3_eq_sum (x : Qutrit3) :
    x = x 0 • e3 0 + x 1 • e3 1 + x 2 • e3 2 := by
  ext j
  fin_cases j <;> simp [e3]

private noncomputable def rankOne3 (v : Qutrit3) : Qutrit3 →ₗ[ℂ] Qutrit3 :=
  (InnerProductSpace.rankOne ℂ v v : Qutrit3 →ₗ[ℂ] Qutrit3)

private lemma rankOne3_apply (v x : Qutrit3) : rankOne3 v x = ⟪v, x⟫_ℂ • v := rfl

private lemma isPositive_rankOne3 (v : Qutrit3) : (rankOne3 v).IsPositive :=
  (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
    (InnerProductSpace.isPositive_rankOne_self v)

private lemma isStarProjection_rankOne3 {v : Qutrit3} (hv : ‖v‖ = 1) :
    IsStarProjection (rankOne3 v) := by
  rw [LinearMap.isStarProjection_iff_isSymmetricProjection]
  refine ⟨?_, (isPositive_rankOne3 v).isSymmetric⟩
  have hv1 : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  ext x
  simp only [mul_apply_eq_comp, rankOne3_apply, inner_smul_right, hv1, mul_one]

private lemma inner_e2_eq_zero {i j : Fin 2} (hij : i ≠ j) : ⟪e2 i, e2 j⟫_ℂ = 0 := by
  simp [inner_e2, hij]

private lemma inner_e2_left (i : Fin 2) (x : Qubit2) : ⟪e2 i, x⟫_ℂ = x i := by
  simp [e2, EuclideanSpace.inner_single_left]

private lemma qubit2_eq_sum (x : Qubit2) :
    x = x 0 • e2 0 + x 1 • e2 1 := by
  ext j
  fin_cases j <;> simp [e2]

private lemma rankOne2_e2 (i j : Fin 2) :
    rankOne2 (e2 i) (e2 j) = if i = j then e2 i else 0 := by
  rw [rankOne2_apply, inner_e2]
  split_ifs <;> simp

private lemma trace_mul_rankOne2 (P : Qubit2 →ₗ[ℂ] Qubit2) (v : Qubit2) :
    LinearMap.trace ℂ Qubit2 (P * rankOne2 v) = ⟪v, P v⟫_ℂ :=
  QuantumInformation.trace_mul_rankOne_self P v

private lemma inner_e3_left (i : Fin 3) (x : Qutrit3) : ⟪e3 i, x⟫_ℂ = x i := by
  simp [e3, EuclideanSpace.inner_single_left]

private lemma rankOne3_e3 (i j : Fin 3) :
    rankOne3 (e3 i) (e3 j) = if i = j then e3 i else 0 := by
  rw [rankOne3_apply, inner_e3]
  split_ifs <;> simp

private lemma trace_mul_rankOne3 (P : Qutrit3 →ₗ[ℂ] Qutrit3) (v : Qutrit3) :
    LinearMap.trace ℂ Qutrit3 (P * rankOne3 v) = ⟪v, P v⟫_ℂ :=
  QuantumInformation.trace_mul_rankOne_self P v

private lemma mem_positiveSpectralSubspace_of_apply_eq_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {D : H →ₗ[ℂ] H} (hD : D.IsSymmetric) {v : H} {c : ℝ} (hc : 0 < c)
    (hv : D v = (c : ℂ) • v) :
    v ∈ hD.positiveSpectralSubspace rfl := by
  rw [hD.mem_positiveSpectralSubspace_iff rfl]
  set b := hD.eigenvectorBasis rfl
  set η := hD.eigenvalues rfl
  intro i hi
  have hne : b.toBasis.repr v i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hinner_ne : ⟪b i, v⟫_ℂ ≠ 0 := by
    change b.repr v i ≠ 0 at hne
    rwa [b.repr_apply_apply] at hne
  have hbi : D (b i) = (η i : ℂ) • b i := hD.apply_eigenvectorBasis rfl i
  have heq : (η i : ℂ) * ⟪b i, v⟫_ℂ = (c : ℂ) * ⟪b i, v⟫_ℂ := by
    calc
      (η i : ℂ) * ⟪b i, v⟫_ℂ = ⟪(η i : ℂ) • b i, v⟫_ℂ := by
        rw [inner_smul_left, Complex.conj_ofReal]
      _ = ⟪D (b i), v⟫_ℂ := by rw [← hbi]
      _ = ⟪b i, D v⟫_ℂ := hD (b i) v
      _ = (c : ℂ) * ⟪b i, v⟫_ℂ := by rw [hv, inner_smul_right]
  have hη_eq : η i = c := Complex.ofReal_inj.mp (mul_right_cancel₀ hinner_ne heq)
  rwa [hη_eq]

private lemma mem_orthogonal_positiveSpectralSubspace_of_apply_eq_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {D : H →ₗ[ℂ] H} (hD : D.IsSymmetric) {v : H} {c : ℝ} (hc : c ≤ 0)
    (hv : D v = (c : ℂ) • v) :
    v ∈ (hD.positiveSpectralSubspace rfl)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro u hu
  rw [hD.mem_positiveSpectralSubspace_iff rfl] at hu
  set b := hD.eigenvectorBasis rfl
  set η := hD.eigenvalues rfl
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
    have hbi : D (b i) = (η i : ℂ) • b i := hD.apply_eigenvectorBasis rfl i
    have heq : (η i : ℂ) * ⟪b i, v⟫_ℂ = (c : ℂ) * ⟪b i, v⟫_ℂ := by
      calc
        (η i : ℂ) * ⟪b i, v⟫_ℂ = ⟪(η i : ℂ) • b i, v⟫_ℂ := by
          rw [inner_smul_left, Complex.conj_ofReal]
        _ = ⟪D (b i), v⟫_ℂ := by rw [← hbi]
        _ = ⟪b i, D v⟫_ℂ := hD (b i) v
        _ = (c : ℂ) * ⟪b i, v⟫_ℂ := by rw [hv, inner_smul_right]
    have hsub : ((η i : ℂ) - (c : ℂ)) * ⟪b i, v⟫_ℂ = 0 := by linear_combination heq
    have hzero : ⟪b i, v⟫_ℂ = 0 :=
      (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne_c)
    have hzero_vb : ⟪v, b i⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hzero, map_zero]
    simp [hzero_vb]

private lemma qlrtProjector_apply_of_apply_eq_smul_pos
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {ρ₁ ρ₀ : H →ₗ[ℂ] H} (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ)
    {v : H} {c : ℝ} (hc : 0 < c)
    (hv : likelihoodDiff ρ₁ ρ₀ τ v = (c : ℂ) • v) :
    qlrtProjector hρ₁ hρ₀ τ v = v := by
  rw [qlrtProjector_def, ContinuousLinearMap.coe_coe, Submodule.starProjection_eq_self_iff,
    qlrtSubspace_def]
  exact mem_positiveSpectralSubspace_of_apply_eq_smul
    (isSymmetric_likelihoodDiff hρ₁ hρ₀ τ) hc hv

private lemma qlrtProjector_apply_of_apply_eq_smul_nonpos
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {ρ₁ ρ₀ : H →ₗ[ℂ] H} (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) (τ : ℝ)
    {v : H} {c : ℝ} (hc : c ≤ 0)
    (hv : likelihoodDiff ρ₁ ρ₀ τ v = (c : ℂ) • v) :
    qlrtProjector hρ₁ hρ₀ τ v = 0 := by
  rw [qlrtProjector_def, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_apply_eq_zero_iff, qlrtSubspace_def]
  exact mem_orthogonal_positiveSpectralSubspace_of_apply_eq_smul
    (isSymmetric_likelihoodDiff hρ₁ hρ₀ τ) hc hv

end PrivateHelpers

section LinearAndPowerWitnesses

/-- Non-degenerate $\mathbb{C}^2$ joint-hypothesis witness for `qlrt_optimal_linear_weight` and
`isOptimalReceiverMeasurement_qlrtProjector_linear` with distinct density operators
$\rho_1 = \frac{3}{4}|0\rangle\langle 0| + \frac{1}{4}|1\rangle\langle 1|$ and
$\rho_0 = \frac{1}{4}|0\rangle\langle 0| + \frac{3}{4}|1\rangle\langle 1|$, prior
$(p_0, p_1) = (1/3, 2/3)$, payoffs $u_{00} = -2, u_{01} = 1, u_{10} = 2, u_{11} = -3$,
and $|\Phi\rangle = |0\rangle$. -/
theorem exists_isOptimalReceiverMeasurement_linear_witness :
    ∃ (ρ₁ ρ₀ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (Φ : EuclideanSpace ℂ (Fin 2))
      (hρ₁ : QuantumInformation.IsDensityOperator ρ₁)
      (hρ₀ : QuantumInformation.IsDensityOperator ρ₀),
      ρ₁ ≠ ρ₀ ∧
      IsValidPrior (1 / 3) (2 / 3) ∧
      ‖Φ‖ = 1 ∧
      0 < (2 / 3 : ℝ) * (⟪Φ, ρ₁ Φ⟫_ℂ).re ∧
      IsOptimalReceiverMeasurement id (-2) 1 2 (-3) ρ₁ ρ₀
        (qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric
          (linearOptimalThreshold (-2) 1 2 (-3) ρ₁ ρ₀ (1 / 3) (2 / 3) Φ))
        (1 / 3) (2 / 3) Φ := by
  let ρ₁ : Qubit2 →ₗ[ℂ] Qubit2 :=
    ((3 / 4 : ℝ) : ℂ) • rankOne2 (e2 0) + ((1 / 4 : ℝ) : ℂ) • rankOne2 (e2 1)
  let ρ₀ : Qubit2 →ₗ[ℂ] Qubit2 :=
    ((1 / 4 : ℝ) : ℂ) • rankOne2 (e2 0) + ((3 / 4 : ℝ) : ℂ) • rankOne2 (e2 1)
  let Φ : Qubit2 := e2 0
  have hρ₁ : QuantumInformation.IsDensityOperator ρ₁ :=
    isDensityOperator_convex2 (by norm_num) (by norm_num) (by norm_num)
      (norm_e2 0) (norm_e2 1)
  have hρ₀ : QuantumInformation.IsDensityOperator ρ₀ :=
    isDensityOperator_convex2 (by norm_num) (by norm_num) (by norm_num)
      (norm_e2 0) (norm_e2 1)
  have hinner₁ : (⟪Φ, ρ₁ Φ⟫_ℂ).re = 3 / 4 := by
    have happly : ρ₁ Φ = ((3 / 4 : ℝ) : ℂ) • e2 0 := by
      simp [ρ₁, Φ, rankOne2_e2]
    rw [happly, inner_smul_right, inner_e2_self, mul_one, Complex.ofReal_re]
  have hinner₀ : (⟪Φ, ρ₀ Φ⟫_ℂ).re = 1 / 4 := by
    have happly : ρ₀ Φ = ((1 / 4 : ℝ) : ℂ) • e2 0 := by
      simp [ρ₀, Φ, rankOne2_e2]
    rw [happly, inner_smul_right, inner_e2_self, mul_one, Complex.ofReal_re]
  have hne : ρ₁ ≠ ρ₀ := fun h ↦ by
    have h0 := congr_arg (fun T : Qubit2 →ₗ[ℂ] Qubit2 ↦ (⟪Φ, T Φ⟫_ℂ).re) h
    rw [hinner₁, hinner₀] at h0
    norm_num at h0
  have hprior : IsValidPrior (1 / 3) (2 / 3) := ⟨by norm_num, by norm_num, by norm_num⟩
  have hΦ : ‖Φ‖ = 1 := norm_e2 0
  have hpos₁ : 0 < (2 / 3 : ℝ) * (⟪Φ, ρ₁ Φ⟫_ℂ).re := by
    rw [hinner₁]
    norm_num
  refine ⟨ρ₁, ρ₀, Φ, hρ₁, hρ₀, hne, hprior, hΦ, hpos₁, ?_⟩
  exact isOptimalReceiverMeasurement_qlrtProjector_linear hρ₁ hρ₀
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hprior hpos₁

/-- Non-degenerate $\mathbb{C}^3$ joint-hypothesis witness for `qlrt_optimal_power_weight` with
$\epsilon = 1/2$, $\tau = 1$, distinct density operators
$\rho_1 = \frac{1}{2}|0\rangle\langle 0| + \frac{1}{2}|1\rangle\langle 1|$ and
$\rho_0 = \frac{1}{4}|0\rangle\langle 0| + \frac{1}{2}|1\rangle\langle 1| +
\frac{1}{4}|2\rangle\langle 2|$, and distinct matched-detection effect
$P' = |1\rangle\langle 1| \ne P^*_1 = |0\rangle\langle 0|$. -/
theorem exists_qlrt_optimal_power_weight_witness :
    ∃ (ρ₁ ρ₀ P' : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
      (Φ : EuclideanSpace ℂ (Fin 3))
      (hρ₁ : QuantumInformation.IsDensityOperator ρ₁)
      (hρ₀ : QuantumInformation.IsDensityOperator ρ₀),
      ρ₁ ≠ ρ₀ ∧
      IsValidPrior (1 / 2) (1 / 2) ∧
      ‖Φ‖ = 1 ∧
      0 < (1 / 2 : ℝ) * (⟪Φ, ρ₀ Φ⟫_ℂ).re + (1 / 2 : ℝ) * (⟪Φ, ρ₁ Φ⟫_ℂ).re ∧
      P'.IsPositive ∧
      (1 - P').IsPositive ∧
      P' ≠ qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric 1 ∧
      detectionRate ρ₁ P' =
        detectionRate ρ₁ (qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric 1) ∧
      humanWeightedRisk (prospectWeight (1 / 2)) (-2) 1 2 (-3) ρ₁ ρ₀
        (qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric 1)
        (1 / 2) (1 / 2) Φ ≤
      humanWeightedRisk (prospectWeight (1 / 2)) (-2) 1 2 (-3) ρ₁ ρ₀ P'
        (1 / 2) (1 / 2) Φ := by
  let ρ₁ : Qutrit3 →ₗ[ℂ] Qutrit3 :=
    ((1 / 2 : ℝ) : ℂ) • rankOne3 (e3 0) + ((1 / 2 : ℝ) : ℂ) • rankOne3 (e3 1)
  let ρ₀ : Qutrit3 →ₗ[ℂ] Qutrit3 :=
    ((1 / 4 : ℝ) : ℂ) • rankOne3 (e3 0) + ((1 / 2 : ℝ) : ℂ) • rankOne3 (e3 1) +
      ((1 / 4 : ℝ) : ℂ) • rankOne3 (e3 2)
  let P' : Qutrit3 →ₗ[ℂ] Qutrit3 := rankOne3 (e3 1)
  let Φ : Qutrit3 := e3 0
  have hρ₁ : QuantumInformation.IsDensityOperator ρ₁ :=
    isDensityOperator_convex2 (by norm_num) (by norm_num) (by norm_num)
      (norm_e3 0) (norm_e3 1)
  have hρ₀ : QuantumInformation.IsDensityOperator ρ₀ :=
    isDensityOperator_convex3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (norm_e3 0) (norm_e3 1) (norm_e3 2)
  have hρ₁_0 : ρ₁ (e3 0) = ((1 / 2 : ℝ) : ℂ) • e3 0 := by simp [ρ₁, rankOne3_e3]
  have hρ₁_1 : ρ₁ (e3 1) = ((1 / 2 : ℝ) : ℂ) • e3 1 := by simp [ρ₁, rankOne3_e3]
  have hρ₁_2 : ρ₁ (e3 2) = 0 := by simp [ρ₁, rankOne3_e3]
  have hρ₀_0 : ρ₀ (e3 0) = ((1 / 4 : ℝ) : ℂ) • e3 0 := by simp [ρ₀, rankOne3_e3]
  have hρ₀_1 : ρ₀ (e3 1) = ((1 / 2 : ℝ) : ℂ) • e3 1 := by simp [ρ₀, rankOne3_e3]
  have hρ₀_2 : ρ₀ (e3 2) = ((1 / 4 : ℝ) : ℂ) • e3 2 := by simp [ρ₀, rankOne3_e3]
  have hinner₁ : (⟪Φ, ρ₁ Φ⟫_ℂ).re = 1 / 2 := by
    change (⟪e3 0, ρ₁ (e3 0)⟫_ℂ).re = 1 / 2
    rw [hρ₁_0, inner_smul_right, inner_e3_self, mul_one, Complex.ofReal_re]
  have hinner₀ : (⟪Φ, ρ₀ Φ⟫_ℂ).re = 1 / 4 := by
    change (⟪e3 0, ρ₀ (e3 0)⟫_ℂ).re = 1 / 4
    rw [hρ₀_0, inner_smul_right, inner_e3_self, mul_one, Complex.ofReal_re]
  have hne : ρ₁ ≠ ρ₀ := fun h ↦ by
    have h0 := congr_arg (fun T : Qutrit3 →ₗ[ℂ] Qutrit3 ↦ (⟪Φ, T Φ⟫_ℂ).re) h
    rw [hinner₁, hinner₀] at h0
    norm_num at h0
  have hprior : IsValidPrior (1 / 2) (1 / 2) := ⟨by norm_num, by norm_num, by norm_num⟩
  have hΦ : ‖Φ‖ = 1 := norm_e3 0
  have hden : 0 < (1 / 2 : ℝ) * (⟪Φ, ρ₀ Φ⟫_ℂ).re + (1 / 2 : ℝ) * (⟪Φ, ρ₁ Φ⟫_ℂ).re := by
    rw [hinner₀, hinner₁]
    norm_num
  have hP'_proj : IsStarProjection P' := isStarProjection_rankOne3 (norm_e3 1)
  have hP'₀ : P'.IsPositive := IsStarProjection.isPositive hP'_proj
  have hP'₁ : (1 - P').IsPositive := IsStarProjection.isPositive_one_sub hP'_proj
  have hD0 : likelihoodDiff ρ₁ ρ₀ 1 (e3 0) = ((1 / 4 : ℝ) : ℂ) • e3 0 := by
    rw [likelihoodDiff_def, LinearMap.sub_apply, LinearMap.smul_apply, hρ₁_0, hρ₀_0]
    push_cast
    rw [one_smul, ← sub_smul]
    norm_num
  have hD1 : likelihoodDiff ρ₁ ρ₀ 1 (e3 1) = ((0 : ℝ) : ℂ) • e3 1 := by
    rw [likelihoodDiff_def, LinearMap.sub_apply, LinearMap.smul_apply, hρ₁_1, hρ₀_1]
    push_cast
    rw [one_smul, sub_self, zero_smul]
  have hD2 : likelihoodDiff ρ₁ ρ₀ 1 (e3 2) = ((-1 / 4 : ℝ) : ℂ) • e3 2 := by
    rw [likelihoodDiff_def, LinearMap.sub_apply, LinearMap.smul_apply, hρ₁_2, hρ₀_2]
    push_cast
    rw [one_smul, zero_sub, ← neg_smul]
    norm_num
  have hPstar_eq :
      qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric 1 = rankOne3 (e3 0) := by
    have hp0 := qlrtProjector_apply_of_apply_eq_smul_pos
      hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric 1 (by norm_num) hD0
    have hp1 := qlrtProjector_apply_of_apply_eq_smul_nonpos
      hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric 1 (by norm_num) hD1
    have hp2 := qlrtProjector_apply_of_apply_eq_smul_nonpos
      hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric 1 (by norm_num) hD2
    refine LinearMap.ext fun x ↦ ?_
    conv_lhs => rw [qutrit3_eq_sum x]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hp0, hp1, hp2, smul_zero, smul_zero,
      add_zero, add_zero, rankOne3_apply, inner_e3_left]
  have hP'_ne : P' ≠ qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric 1 := by
    rw [hPstar_eq]
    intro h
    have h0 := congr_arg (fun T : Qutrit3 →ₗ[ℂ] Qutrit3 ↦ ⟪e3 0, T (e3 0)⟫_ℂ) h
    simp only [P', rankOne3_e3, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      inner_zero_right, inner_e3_self] at h0
    exact zero_ne_one h0
  have hdet : ∀ P : Qutrit3 →ₗ[ℂ] Qutrit3,
      detectionRate ρ₁ P = (1 / 2 : ℝ) * (⟪e3 0, P (e3 0)⟫_ℂ).re +
        (1 / 2 : ℝ) * (⟪e3 1, P (e3 1)⟫_ℂ).re := fun P ↦ by
    rw [detectionRate_def, show P * ρ₁ =
      ((1 / 2 : ℝ) : ℂ) • (P * rankOne3 (e3 0)) +
        ((1 / 2 : ℝ) : ℂ) • (P * rankOne3 (e3 1)) by
        simp [ρ₁, mul_add],
      map_add, map_smul, map_smul, trace_mul_rankOne3, trace_mul_rankOne3,
      smul_eq_mul, smul_eq_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hPD : detectionRate ρ₁ P' =
      detectionRate ρ₁ (qlrtProjector hρ₁.isPositive.isSymmetric hρ₀.isPositive.isSymmetric 1) := by
    rw [hPstar_eq, hdet, hdet]
    simp only [P', rankOne3_e3, show (1 : Fin 3) ≠ 0 by decide,
      show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte, inner_zero_right, inner_e3_self,
      Complex.zero_re, Complex.one_re]
    norm_num
  refine ⟨ρ₁, ρ₀, P', Φ, hρ₁, hρ₀, hne, hprior, hΦ, hden, hP'₀, hP'₁, hP'_ne, hPD, ?_⟩
  exact qlrt_optimal_power_weight hρ₁ hρ₀ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hprior hden (by norm_num) hP'₀ hP'₁ hPD

end LinearAndPowerWitnesses

section PersuasionWitness

/-- Non-degenerate Stackelberg Bayesian persuasion equilibrium witness for
`IsBayesianPersuasionSolution` on $\mathbb{C}^2$ with
sender objective $V(\rho_1, \rho_0, P) = P_D(\rho_1, P) - P_F(\rho_0, P)$, linear weighting
$w = \mathrm{id}$, payoffs $u_{00} = u_{11} = -1$, $u_{01} = u_{10} = 1$, uniform prior
$(p_0, p_1) = (1/2, 1/2)$, cognitive prospect state
$|\Phi\rangle = \sqrt{1/2}(|0\rangle + |1\rangle)$, and optimal tuple
$(\rho_1^*, \rho_0^*, P^*) = (|0\rangle\langle 0|, |1\rangle\langle 1|, |0\rangle\langle 0|)$. -/
theorem exists_isBayesianPersuasionSolution_witness :
    ∃ (Φ : EuclideanSpace ℂ (Fin 2))
      (ρ₁_star ρ₀_star P_star : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      ‖Φ‖ = 1 ∧
      ρ₁_star ≠ ρ₀_star ∧
      detectionRate ρ₁_star P_star - falseAlarmRate ρ₀_star P_star = 1 ∧
      IsBayesianPersuasionSolution (fun ρ₁ ρ₀ P ↦ detectionRate ρ₁ P - falseAlarmRate ρ₀ P)
        id (-1) 1 1 (-1) (1 / 2) (1 / 2) Φ ρ₁_star ρ₀_star P_star := by
  let s : ℝ := Real.sqrt (1 / 2)
  have hs_sq : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  let Φ : Qubit2 := (s : ℂ) • e2 0 + (s : ℂ) • e2 1
  let ρ₁_star : Qubit2 →ₗ[ℂ] Qubit2 := rankOne2 (e2 0)
  let ρ₀_star : Qubit2 →ₗ[ℂ] Qubit2 := rankOne2 (e2 1)
  let P_star : Qubit2 →ₗ[ℂ] Qubit2 := rankOne2 (e2 0)
  have hΦ_norm : ‖Φ‖ = 1 := by
    have hΦ_sq : ‖Φ‖ ^ 2 = 1 := by
      rw [← Complex.ofReal_inj]
      push_cast
      change (RCLike.ofReal ‖Φ‖) ^ 2 = 1
      rw [← inner_self_eq_norm_sq_to_K]
      simp only [Φ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        inner_e2_self, inner_e2_eq_zero (show (0 : Fin 2) ≠ 1 by decide),
        inner_e2_eq_zero (show (1 : Fin 2) ≠ 0 by decide),
        Complex.conj_ofReal, mul_one, mul_zero, add_zero, zero_add]
      exact_mod_cast (by linear_combination hs_sq + hs_sq : s * s + s * s = 1)
    nlinarith [norm_nonneg Φ]
  have hne : ρ₁_star ≠ ρ₀_star := fun h ↦ by
    have h0 := congr_arg (fun T : Qubit2 →ₗ[ℂ] Qubit2 ↦ ⟪e2 0, T (e2 0)⟫_ℂ) h
    simp only [ρ₁_star, ρ₀_star, rankOne2_e2, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, inner_e2_self, inner_zero_right] at h0
    exact one_ne_zero h0
  have hdet_star : detectionRate ρ₁_star P_star = 1 := by
    rw [detectionRate_def, trace_mul_rankOne2]
    simp only [P_star, rankOne2_e2, ↓reduceIte]
    rw [inner_e2_self, Complex.one_re]
  have hfa_star : falseAlarmRate ρ₀_star P_star = 0 := by
    rw [falseAlarmRate_def, trace_mul_rankOne2]
    simp [P_star, rankOne2_e2, show (0 : Fin 2) ≠ 1 by decide]
  have hV_star : detectionRate ρ₁_star P_star - falseAlarmRate ρ₀_star P_star = 1 := by
    rw [hdet_star, hfa_star]
    norm_num
  have hρ₁_star : QuantumInformation.IsDensityOperator ρ₁_star :=
    QuantumInformation.isDensityOperator_rankOne (norm_e2 0)
  have hρ₀_star : QuantumInformation.IsDensityOperator ρ₀_star :=
    QuantumInformation.isDensityOperator_rankOne (norm_e2 1)
  have hinner_e0_Φ : ⟪e2 0, Φ⟫_ℂ = (s : ℂ) := by
    simp only [Φ, inner_add_right, inner_smul_right, inner_e2_self,
      inner_e2_eq_zero (show (0 : Fin 2) ≠ 1 by decide), mul_one, mul_zero, add_zero]
  have hinner_e1_Φ : ⟪e2 1, Φ⟫_ℂ = (s : ℂ) := by
    simp only [Φ, inner_add_right, inner_smul_right, inner_e2_self,
      inner_e2_eq_zero (show (1 : Fin 2) ≠ 0 by decide), mul_one, mul_zero, zero_add]
  have hinner_Φ_e0 : ⟪Φ, e2 0⟫_ℂ = (s : ℂ) := by
    rw [← inner_conj_symm, hinner_e0_Φ, Complex.conj_ofReal]
  have hinner_Φ_e1 : ⟪Φ, e2 1⟫_ℂ = (s : ℂ) := by
    rw [← inner_conj_symm, hinner_e1_Φ, Complex.conj_ofReal]
  have hinner₁ : (⟪Φ, ρ₁_star Φ⟫_ℂ).re = 1 / 2 := by
    simp only [ρ₁_star, rankOne2_apply, inner_smul_right, hinner_e0_Φ, hinner_Φ_e0]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    linear_combination hs_sq
  have hinner₀ : (⟪Φ, ρ₀_star Φ⟫_ℂ).re = 1 / 2 := by
    simp only [ρ₀_star, rankOne2_apply, inner_smul_right, hinner_e1_Φ, hinner_Φ_e1]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    linear_combination hs_sq
  have hprior : IsValidPrior (1 / 2) (1 / 2) := ⟨by norm_num, by norm_num, by norm_num⟩
  have hpos₁ : 0 < (1 / 2 : ℝ) * (⟪Φ, ρ₁_star Φ⟫_ℂ).re := by
    rw [hinner₁]
    norm_num
  have hqlrt_opt := isOptimalReceiverMeasurement_qlrtProjector_linear hρ₁_star hρ₀_star
    (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hprior hpos₁
  have hτ_eq :
      linearOptimalThreshold (-1) 1 1 (-1) ρ₁_star ρ₀_star (1 / 2) (1 / 2) Φ = 1 := by
    rw [linearOptimalThreshold_def, hinner₀, hinner₁]
    norm_num
  have hD0 : likelihoodDiff ρ₁_star ρ₀_star 1 (e2 0) = ((1 : ℝ) : ℂ) • e2 0 := by
    rw [likelihoodDiff_def, LinearMap.sub_apply, LinearMap.smul_apply]
    simp [ρ₁_star, ρ₀_star, rankOne2_e2, show (1 : Fin 2) ≠ 0 by decide]
  have hD1 : likelihoodDiff ρ₁_star ρ₀_star 1 (e2 1) = ((-1 : ℝ) : ℂ) • e2 1 := by
    rw [likelihoodDiff_def, LinearMap.sub_apply, LinearMap.smul_apply]
    simp [ρ₁_star, ρ₀_star, rankOne2_e2, show (0 : Fin 2) ≠ 1 by decide]
  have hPstar_eq :
      qlrtProjector hρ₁_star.isPositive.isSymmetric hρ₀_star.isPositive.isSymmetric 1 = P_star := by
    have hp0 := qlrtProjector_apply_of_apply_eq_smul_pos
      hρ₁_star.isPositive.isSymmetric hρ₀_star.isPositive.isSymmetric 1 (by norm_num) hD0
    have hp1 := qlrtProjector_apply_of_apply_eq_smul_nonpos
      hρ₁_star.isPositive.isSymmetric hρ₀_star.isPositive.isSymmetric 1 (by norm_num) hD1
    refine LinearMap.ext fun x ↦ ?_
    conv_lhs => rw [qubit2_eq_sum x]
    rw [map_add, map_smul, map_smul, hp0, hp1, smul_zero, add_zero]
    simp [P_star, rankOne2_apply, inner_e2_left]
  have hopt_star :
      IsOptimalReceiverMeasurement id (-1) 1 1 (-1) ρ₁_star ρ₀_star P_star (1 / 2) (1 / 2) Φ := by
    rw [hτ_eq, hPstar_eq] at hqlrt_opt
    exact hqlrt_opt
  refine ⟨Φ, ρ₁_star, ρ₀_star, P_star, hΦ_norm, hne, hV_star, hρ₁_star, hρ₀_star, hopt_star, ?_⟩
  intro ρ₁ ρ₀ P hρ₁ hρ₀ hopt
  have hPD : detectionRate ρ₁ P ≤ 1 := (detectionRate_mem_Icc hρ₁ hopt.2.1 hopt.2.2.1).2
  have hPF : 0 ≤ falseAlarmRate ρ₀ P := (falseAlarmRate_mem_Icc hρ₀ hopt.2.1 hopt.2.2.1).1
  dsimp only
  rw [hV_star]
  linarith

end PersuasionWitness

section GaussianProspectState

/-- A non-degenerate real Gaussian density `gaussianPDFReal μ v` (`v ≠ 0`) satisfies
`IsProbDensity` with respect to Lebesgue measure (`main.tex:365-368`, Figure 3). -/
theorem isProbDensity_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsProbDensity MeasureTheory.volume (ProbabilityTheory.gaussianPDFReal μ v) :=
  ⟨Filter.Eventually.of_forall (ProbabilityTheory.gaussianPDFReal_nonneg μ v),
    ProbabilityTheory.integral_gaussianPDFReal_eq_one μ hv⟩

private lemma norm_rankOne_sub_rankOne_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u w : E) :
    ‖(InnerProductSpace.rankOne ℂ u u : E →L[ℂ] E) -
        (InnerProductSpace.rankOne ℂ w w : E →L[ℂ] E)‖ ≤
      (‖u‖ + ‖w‖) * ‖u - w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg w)) (norm_nonneg (u - w))) fun x ↦ ?_
  have hsub :
      ((InnerProductSpace.rankOne ℂ u u : E →L[ℂ] E) -
          (InnerProductSpace.rankOne ℂ w w : E →L[ℂ] E)) x =
        ⟪u - w, x⟫_ℂ • u + ⟪w, x⟫_ℂ • (u - w) := by
    simp only [sub_apply, InnerProductSpace.rankOne_apply,
      inner_sub_left, sub_smul, smul_sub]
    abel
  rw [hsub]
  calc
    ‖⟪u - w, x⟫_ℂ • u + ⟪w, x⟫_ℂ • (u - w)‖
        ≤ ‖⟪u - w, x⟫_ℂ • u‖ + ‖⟪w, x⟫_ℂ • (u - w)‖ := norm_add_le _ _
    _ = ‖⟪u - w, x⟫_ℂ‖ * ‖u‖ + ‖⟪w, x⟫_ℂ‖ * ‖u - w‖ := by rw [norm_smul, norm_smul]
    _ ≤ (‖u - w‖ * ‖x‖) * ‖u‖ + (‖w‖ * ‖x‖) * ‖u - w‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg u))
        (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg (u - w)))
    _ = (‖u‖ + ‖w‖) * ‖u - w‖ * ‖x‖ := by ring

private lemma continuous_rankOne_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Continuous (fun u : E ↦ (InnerProductSpace.rankOne ℂ u u : E →L[ℂ] E)) := by
  rw [Metric.continuous_iff]
  intro w ε hε
  let M : ℝ := 2 * ‖w‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), lt_min one_pos (div_pos hε (by positivity)), fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu1 : ‖u - w‖ < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : ‖u - w‖ < ε / (2 * M) := lt_of_lt_of_le hu (min_le_right _ _)
  have hu_bound : ‖u‖ ≤ ‖w‖ + 1 := by
    have htri := norm_le_norm_sub_add u w
    linarith
  have hle : ‖u‖ + ‖w‖ ≤ M := by
    dsimp [M]
    linarith
  have hop := norm_rankOne_sub_rankOne_le u w
  calc
    ‖(InnerProductSpace.rankOne ℂ u u : E →L[ℂ] E) -
        (InnerProductSpace.rankOne ℂ w w : E →L[ℂ] E)‖
        ≤ (‖u‖ + ‖w‖) * ‖u - w‖ := hop
    _ ≤ M * ‖u - w‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hu2 hM
    _ = ε / 2 := by
      have hM_ne : M ≠ 0 := hM.ne'
      field_simp [hM_ne]
    _ < ε := half_lt_self hε

private lemma continuous_prospectState {H_C H_I : Type*} [NormedAddCommGroup H_C]
    [InnerProductSpace ℂ H_C] [NormedAddCommGroup H_I] [InnerProductSpace ℂ H_I]
    {K : Type*} [Fintype K] {ψ : ℝ → H_C} {φ : K → H_I} {a : ℝ → K → ℂ}
    (hψ_cont : Continuous ψ) (ha_cont : Continuous a) :
    Continuous (prospectState ψ φ a) := by
  have hfun : prospectState ψ φ a = fun s ↦ ∑ k, a s k • (ψ s ⊗ₜ[ℂ] φ k) :=
    funext (prospectState_def ψ φ a)
  rw [hfun]
  have hk : ∀ k : K, Continuous (fun s ↦ a s k • (ψ s ⊗ₜ[ℂ] φ k)) := by
    intro k
    have ha_k : Continuous (fun s ↦ a s k) := (continuous_apply k).comp ha_cont
    have htmul : Continuous (fun s ↦ ψ s ⊗ₜ[ℂ] φ k) :=
      TensorProduct.continuous_tmul.comp (hψ_cont.prodMk continuous_const)
    exact ha_k.smul htmul
  have hsum : ∀ S : Finset K, Continuous (fun s ↦ ∑ k ∈ S, a s k • (ψ s ⊗ₜ[ℂ] φ k)) := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
      simpa using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : H_C ⊗[ℂ] H_I)))
    | insert k S hkS ih =>
      have : (fun s ↦ ∑ j ∈ insert k S, a s j • (ψ s ⊗ₜ[ℂ] φ j)) =
          fun s ↦ a s k • (ψ s ⊗ₜ[ℂ] φ k) + ∑ j ∈ S, a s j • (ψ s ⊗ₜ[ℂ] φ j) := by
        ext s
        exact Finset.sum_insert hkS
      rw [this]
      exact (hk k).add ih
  exact hsum Finset.univ

/-- Every Gaussian continuous-signal mixed prospect state
`integralMixedProspectState MeasureTheory.volume (ProbabilityTheory.gaussianPDFReal μ v) ψ φ a`
is a density operator (`main.tex:365-368`, Figure 3). -/
theorem isDensityOperator_gaussianMixedProspectState
    {H_C H_I : Type*} [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    [NormedAddCommGroup H_I] [InnerProductSpace ℂ H_I] [FiniteDimensional ℂ H_I]
    {K : Type*} [Fintype K] (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (ψ : ℝ → H_C) (φ : K → H_I) (a : ℝ → K → ℂ)
    (hψ_cont : Continuous ψ) (ha_cont : Continuous a)
    (hψ : ∀ s, ‖ψ s‖ = 1) (hφ : Orthonormal ℂ φ) (ha : ∀ s, ∑ k, ‖a s k‖ ^ 2 = 1) :
    QuantumInformation.IsDensityOperator
      (integralMixedProspectState MeasureTheory.volume
        (ProbabilityTheory.gaussianPDFReal μ v) ψ φ a) := by
  have hcont :
      Continuous (fun s ↦
        (InnerProductSpace.rankOne ℂ (prospectState ψ φ a s)
          (prospectState ψ φ a s) : (H_C ⊗[ℂ] H_I) →L[ℂ] (H_C ⊗[ℂ] H_I))) :=
    continuous_rankOne_self.comp (continuous_prospectState hψ_cont ha_cont)
  exact isDensityOperator_integralMixedProspectState
    (isProbDensity_gaussianPDFReal μ hv) hcont.aestronglyMeasurable hψ hφ ha

/-- Non-degenerate witness of `isDensityOperator_gaussianMixedProspectState` with Gaussian signal
distributions $f_0 = \mathcal{N}(0, 1)$ and $f_1 = \mathcal{N}(1, 1)$ (`main.tex:365-368`,
Figure 3) on $\mathbb{C}^2 \otimes_{\mathbb{C}} \mathbb{C}^2$, yielding distinct density operators
$\rho_1 \ne \rho_0$. -/
theorem exists_gaussianMixedProspectState_witness :
    ∃ (ψ : ℝ → EuclideanSpace ℂ (Fin 2))
      (φ : Fin 2 → EuclideanSpace ℂ (Fin 2))
      (a : ℝ → Fin 2 → ℂ),
      Continuous ψ ∧ Continuous a ∧
      (∀ s, ‖ψ s‖ = 1) ∧ Orthonormal ℂ φ ∧ (∀ s, ∑ k, ‖a s k‖ ^ 2 = 1) ∧
      QuantumInformation.IsDensityOperator
        (integralMixedProspectState MeasureTheory.volume
          (ProbabilityTheory.gaussianPDFReal 0 1) ψ φ a) ∧
      QuantumInformation.IsDensityOperator
        (integralMixedProspectState MeasureTheory.volume
          (ProbabilityTheory.gaussianPDFReal 1 1) ψ φ a) ∧
      integralMixedProspectState MeasureTheory.volume
          (ProbabilityTheory.gaussianPDFReal 1 1) ψ φ a ≠
        integralMixedProspectState MeasureTheory.volume
          (ProbabilityTheory.gaussianPDFReal 0 1) ψ φ a := by
  let ψ : ℝ → Qubit2 := fun _ ↦ e2 0
  let φ : Fin 2 → Qubit2 := e2
  let denom : ℝ → ℝ := fun s ↦ Real.sqrt (1 + s ^ 2)
  let a : ℝ → Fin 2 → ℂ := fun s k ↦
    if k = 0 then ((1 / denom s : ℝ) : ℂ) else ((s / denom s : ℝ) : ℂ)
  have hdenom_pos : ∀ s, 0 < denom s := fun s ↦
    Real.sqrt_pos.mpr (by positivity)
  have hdenom_sq : ∀ s, denom s ^ 2 = 1 + s ^ 2 := fun s ↦
    Real.sq_sqrt (by positivity)
  have hdenom_cont : Continuous denom :=
    (continuous_const.add (continuous_pow 2)).sqrt
  have hψ_cont : Continuous ψ := continuous_const
  have ha_cont : Continuous a := by
    rw [continuous_pi_iff]
    intro k
    fin_cases k
    · have h0 : Continuous fun s : ℝ ↦ ((1 / denom s : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp
          (continuous_const.div hdenom_cont fun s ↦ (hdenom_pos s).ne')
      simpa [a] using h0
    · have h1 : Continuous fun s : ℝ ↦ ((s / denom s : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp
          (continuous_id.div hdenom_cont fun s ↦ (hdenom_pos s).ne')
      simpa [a] using h1
  have hψ_norm : ∀ s, ‖ψ s‖ = 1 := fun _ ↦ norm_e2 0
  have hφ_orth : Orthonormal ℂ φ := orthonormal_iff_ite.mpr inner_e2
  have ha_norm : ∀ s, ∑ k, ‖a s k‖ ^ 2 = 1 := fun s ↦ by
    rw [Fin.sum_univ_two]
    simp only [a, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, hdenom_sq]
    have hpos : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  let ρ₀ := integralMixedProspectState MeasureTheory.volume
    (ProbabilityTheory.gaussianPDFReal 0 1) ψ φ a
  let ρ₁ := integralMixedProspectState MeasureTheory.volume
    (ProbabilityTheory.gaussianPDFReal 1 1) ψ φ a
  have hρ₀ : QuantumInformation.IsDensityOperator ρ₀ :=
    isDensityOperator_gaussianMixedProspectState 0 one_ne_zero ψ φ a
      hψ_cont ha_cont hψ_norm hφ_orth ha_norm
  have hρ₁ : QuantumInformation.IsDensityOperator ρ₁ :=
    isDensityOperator_gaussianMixedProspectState 1 one_ne_zero ψ φ a
      hψ_cont ha_cont hψ_norm hφ_orth ha_norm
  let E := Qubit2 ⊗[ℂ] Qubit2
  let t00 : E := e2 0 ⊗ₜ[ℂ] e2 0
  let t01 : E := e2 0 ⊗ₜ[ℂ] e2 1
  let sh : ℝ := Real.sqrt (1 / 2)
  let u : E := (sh : ℂ) • t00 + (sh : ℂ) • t01
  let P : E →ₗ[ℂ] E := (InnerProductSpace.rankOne ℂ u u : E →ₗ[ℂ] E)
  have hsh_sq : sh ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have ht_inner : ∀ (i₁ i₂ j₁ j₂ : Fin 2),
      ⟪e2 i₁ ⊗ₜ[ℂ] e2 j₁, e2 i₂ ⊗ₜ[ℂ] e2 j₂⟫_ℂ = if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 :=
    fun i₁ i₂ j₁ j₂ ↦ by
      rw [TensorProduct.inner_tmul, inner_e2, inner_e2]
      split_ifs <;> simp_all
  have hdp : ∀ s : ℝ, decisionProb P (prospectState ψ φ a s) = 1 / 2 + s / (1 + s ^ 2) := by
    intro s
    have hΦ : prospectState ψ φ a s =
        ((1 / denom s : ℝ) : ℂ) • t00 + ((s / denom s : ℝ) : ℂ) • t01 := by
      rw [prospectState_def, Fin.sum_univ_two]
      simp [ψ, φ, a, t00, t01]
    have hu_t00 : ⟪u, t00⟫_ℂ = (sh : ℂ) := by
      simp only [u, inner_add_left, inner_smul_left, Complex.conj_ofReal]
      rw [ht_inner 0 0 0 0, ht_inner 0 0 1 0]
      simp
    have hu_t01 : ⟪u, t01⟫_ℂ = (sh : ℂ) := by
      simp only [u, inner_add_left, inner_smul_left, Complex.conj_ofReal]
      rw [ht_inner 0 0 0 1, ht_inner 0 0 1 1]
      simp
    have hu_Φ : ⟪u, prospectState ψ φ a s⟫_ℂ = ((sh * ((1 + s) / denom s) : ℝ) : ℂ) := by
      rw [hΦ, inner_add_right, inner_smul_right, inner_smul_right, hu_t00, hu_t01]
      push_cast
      ring
    have hΦ_u : ⟪prospectState ψ φ a s, u⟫_ℂ = ((sh * ((1 + s) / denom s) : ℝ) : ℂ) := by
      rw [← inner_conj_symm, hu_Φ, Complex.conj_ofReal]
    rw [decisionProb_def]
    change (⟪prospectState ψ φ a s, ⟪u, prospectState ψ φ a s⟫_ℂ • u⟫_ℂ).re = _
    rw [inner_smul_right, hu_Φ, hΦ_u, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hpos : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    calc
      sh * ((1 + s) / denom s) * (sh * ((1 + s) / denom s))
          = sh ^ 2 * ((1 + s) ^ 2 / denom s ^ 2) := by ring
      _ = (1 / 2) * ((1 + s) ^ 2 / (1 + s ^ 2)) := by rw [hsh_sq, hdenom_sq]
      _ = 1 / 2 + s / (1 + s ^ 2) := by field_simp [hpos]; ring
  have hcont_rank :
      Continuous (fun s ↦
        (InnerProductSpace.rankOne ℂ (prospectState ψ φ a s)
          (prospectState ψ φ a s) : E →L[ℂ] E)) :=
    continuous_rankOne_self.comp (continuous_prospectState hψ_cont ha_cont)
  have hFA0 : falseAlarmRate ρ₀ P =
      ∫ s : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 s * (1 / 2 + s / (1 + s ^ 2)) := by
    rw [falseAlarmRate_integralMixedProspectState (isProbDensity_gaussianPDFReal 0 one_ne_zero)
      hcont_rank.aestronglyMeasurable hψ_norm hφ_orth ha_norm P]
    simp_rw [hdp]
  have hFA1 : falseAlarmRate ρ₁ P =
      ∫ s : ℝ, ProbabilityTheory.gaussianPDFReal 1 1 s * (1 / 2 + s / (1 + s ^ 2)) := by
    rw [falseAlarmRate_integralMixedProspectState (isProbDensity_gaussianPDFReal 1 one_ne_zero)
      hcont_rank.aestronglyMeasurable hψ_norm hφ_orth ha_norm P]
    simp_rw [hdp]
  let g0 : ℝ → ℝ := fun s ↦ ProbabilityTheory.gaussianPDFReal 0 1 s * (s / (1 + s ^ 2))
  let g1 : ℝ → ℝ := fun s ↦ ProbabilityTheory.gaussianPDFReal 1 1 s * (s / (1 + s ^ 2))
  have hbound : ∀ s : ℝ, |s / (1 + s ^ 2)| ≤ 1 := fun s ↦ by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + s ^ 2), div_le_one (by positivity)]
    nlinarith [sq_abs s]
  have hrat_cont : Continuous (fun s : ℝ ↦ s / (1 + s ^ 2)) :=
    continuous_id.div (continuous_const.add (continuous_pow 2)) fun s ↦ by
      have hs : (0 : ℝ) < 1 + s ^ 2 := by positivity
      exact hs.ne'
  have hg0_int : MeasureTheory.Integrable g0 MeasureTheory.volume := by
    refine (ProbabilityTheory.integrable_gaussianPDFReal 0 1).mono ?_ ?_
    · exact ((ProbabilityTheory.stronglyMeasurable_gaussianPDFReal 0 1).mul
        hrat_cont.stronglyMeasurable).aestronglyMeasurable
    · filter_upwards with s
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      calc
        |ProbabilityTheory.gaussianPDFReal 0 1 s| * |s / (1 + s ^ 2)|
            ≤ |ProbabilityTheory.gaussianPDFReal 0 1 s| * 1 :=
          mul_le_mul_of_nonneg_left (hbound s) (abs_nonneg _)
        _ = |ProbabilityTheory.gaussianPDFReal 0 1 s| := mul_one _
  have hg1_int : MeasureTheory.Integrable g1 MeasureTheory.volume := by
    refine (ProbabilityTheory.integrable_gaussianPDFReal 1 1).mono ?_ ?_
    · exact ((ProbabilityTheory.stronglyMeasurable_gaussianPDFReal 1 1).mul
        hrat_cont.stronglyMeasurable).aestronglyMeasurable
    · filter_upwards with s
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      calc
        |ProbabilityTheory.gaussianPDFReal 1 1 s| * |s / (1 + s ^ 2)|
            ≤ |ProbabilityTheory.gaussianPDFReal 1 1 s| * 1 :=
          mul_le_mul_of_nonneg_left (hbound s) (abs_nonneg _)
        _ = |ProbabilityTheory.gaussianPDFReal 1 1 s| := mul_one _
  have hg0_odd : ∫ s : ℝ, g0 s = 0 := by
    have hneg : ∀ s : ℝ, g0 (-s) = -g0 s := fun s ↦ by
      simp only [g0, ProbabilityTheory.gaussianPDFReal, sub_zero, neg_sq]
      ring
    have hself := MeasureTheory.integral_neg_eq_self g0 MeasureTheory.volume
    have hneg_int : ∫ s : ℝ, g0 (-s) = -∫ s : ℝ, g0 s := by
      simp_rw [hneg]
      exact MeasureTheory.integral_neg g0
    linarith
  have hg1_pos : 0 < ∫ s : ℝ, g1 s := by
    have hself : ∫ s : ℝ, g1 (-s) = ∫ s : ℝ, g1 s :=
      MeasureTheory.integral_neg_eq_self g1 MeasureTheory.volume
    have hsum_int : MeasureTheory.Integrable (fun s ↦ g1 s + g1 (-s)) MeasureTheory.volume :=
      hg1_int.add hg1_int.comp_neg
    have hsum_eq : ∀ s : ℝ, g1 s + g1 (-s) =
        (ProbabilityTheory.gaussianPDFReal 1 1 s - ProbabilityTheory.gaussianPDFReal 1 1 (-s)) *
          (s / (1 + s ^ 2)) := fun s ↦ by
      simp only [g1, neg_sq]
      ring
    have hnonneg : ∀ s : ℝ, 0 ≤ g1 s + g1 (-s) := fun s ↦ by
      rw [hsum_eq s]
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · have hexp : ProbabilityTheory.gaussianPDFReal 1 1 s <
            ProbabilityTheory.gaussianPDFReal 1 1 (-s) := by
          simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one]
          refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
          nlinarith
        have hfrac : s / (1 + s ^ 2) < 0 := div_neg_of_neg_of_pos hs (by positivity)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hexp.le) hfrac.le
      · simp
      · have hexp : ProbabilityTheory.gaussianPDFReal 1 1 (-s) <
            ProbabilityTheory.gaussianPDFReal 1 1 s := by
          simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one]
          refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
          nlinarith
        have hfrac : 0 < s / (1 + s ^ 2) := div_pos hs (by positivity)
        exact mul_nonneg (sub_nonneg.mpr hexp.le) hfrac.le
    have hcont_sum : Continuous (fun s : ℝ ↦ g1 s + g1 (-s)) := by
      have hpdf1_cont : Continuous (ProbabilityTheory.gaussianPDFReal 1 1) := by
        rw [ProbabilityTheory.gaussianPDFReal_def]
        fun_prop
      have hg1_cont : Continuous g1 := hpdf1_cont.mul hrat_cont
      exact hg1_cont.add (hg1_cont.comp continuous_neg)
    have hpos1 : 0 < g1 1 + g1 (-1) := by
      rw [hsum_eq 1]
      have hexp : ProbabilityTheory.gaussianPDFReal 1 1 (-1) <
          ProbabilityTheory.gaussianPDFReal 1 1 1 := by
        simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one]
        refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
        norm_num
      have hfrac : (0 : ℝ) < 1 / (1 + 1 ^ 2) := by norm_num
      exact mul_pos (sub_pos.mpr hexp) hfrac
    have hpos_int : 0 < ∫ s : ℝ, (g1 s + g1 (-s)) :=
      (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall hnonneg) hsum_int).mpr
        ((isOpen_ne.preimage hcont_sum).measure_pos MeasureTheory.volume ⟨1, hpos1.ne'⟩)
    have hint_sum : ∫ s : ℝ, (g1 s + g1 (-s)) = 2 * ∫ s : ℝ, g1 s := by
      rw [MeasureTheory.integral_add hg1_int hg1_int.comp_neg, hself]
      ring
    linarith
  have hFA0_val : falseAlarmRate ρ₀ P = 1 / 2 := by
    have hhalf : MeasureTheory.Integrable
        (fun s : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 s * (1 / 2)) MeasureTheory.volume :=
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).mul_const (1 / 2)
    have hsplit :
        (fun s : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 s * (1 / 2 + s / (1 + s ^ 2))) =
          fun s ↦ ProbabilityTheory.gaussianPDFReal 0 1 s * (1 / 2) + g0 s := by
      ext s; dsimp [g0]; ring
    rw [hFA0, hsplit, MeasureTheory.integral_add hhalf hg0_int, hg0_odd, add_zero,
      MeasureTheory.integral_mul_const,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul]
  have hFA1_gt : 1 / 2 < falseAlarmRate ρ₁ P := by
    have hhalf : MeasureTheory.Integrable
        (fun s : ℝ ↦ ProbabilityTheory.gaussianPDFReal 1 1 s * (1 / 2)) MeasureTheory.volume :=
      (ProbabilityTheory.integrable_gaussianPDFReal 1 1).mul_const (1 / 2)
    have hsplit :
        (fun s : ℝ ↦ ProbabilityTheory.gaussianPDFReal 1 1 s * (1 / 2 + s / (1 + s ^ 2))) =
          fun s ↦ ProbabilityTheory.gaussianPDFReal 1 1 s * (1 / 2) + g1 s := by
      ext s; dsimp [g1]; ring
    rw [hFA1, hsplit, MeasureTheory.integral_add hhalf hg1_int,
      MeasureTheory.integral_mul_const,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 1 one_ne_zero, one_mul]
    linarith
  refine ⟨ψ, φ, a, hψ_cont, ha_cont, hψ_norm, hφ_orth, ha_norm, hρ₀, hρ₁, fun heq ↦ ?_⟩
  change ρ₁ = ρ₀ at heq
  rw [heq] at hFA1_gt
  linarith

end GaussianProspectState

end Papers.arxiv_2303_11566
