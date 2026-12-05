module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunjoong Kim, Yoichiro Mori, Joshua B
   Plotkin, "Finite population effects on optimal communication for social foragers",
   arXiv:2308.00298 (v1), https://arxiv.org/abs/2308.00298. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2308_00298.InfiniteModel

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Order.IntermediateValue

/-!
# Linear Stability Analysis of the Infinite-Population Steady State

Formalization of Section 2.1.2 (`Linear stability analysis`, eqs. `(226)`–`(285)`) of Kim, Mori,
and Plotkin (`arXiv:2308.00298v1`).

## Main declarations

- `steadyStateSigma`, `steadyStateNu`, `linearizationMatrix`: diagonal entries `σ_i`, rank-one
  factor `ν_i`, and Jacobian matrix `J = A - ν σᵀ` of `infStep f ρ` at `infSteadyState f ρ`.
- `steadyStateSigma_pos`, `steadyStateSigma_lt_one`, `steadyStateNu_pos`, `sum_steadyStateNu`,
  `one_vecMul_linearizationMatrix`, `hasFDerivAt_infStep`: positivity, probability-simplex
  normalization of `ν`, left null-eigenvector `1ᵀ`, and Fréchet differentiability of `infStep`.
- `symmetrizerMatrix`, `symmetrizerInvMatrix`, `symmAlpha`, `symmLinearization`,
  `symmetrizer_conj`, `symmLinearization_isSymm`: diagonal similarity transform
  `Q⁻¹ (A - ν σᵀ) Q = A - α αᵀ` to a real symmetric matrix.
- `symmLinearization_quadForm_nonneg`, `symmLinearization_quadForm_le_sup`,
  `eigenvalue_bounds_linearizationMatrix`, `steadyState_eigenvalue_bounds`: positive
  semi-definiteness and spectral bound `0 ≤ z ≤ max_i σ_i < 1`, establishing local stability.
- `secularFn`, `det_linearizationMatrix_sub_scalar`, `existsUnique_root_secularFn_Ioo`: secular
  determinant factorization and strict eigenvalue interlacing in `(σ_{k+1}, σ_k)`.
-/

namespace Papers.arxiv_2308_00298

open scoped Matrix

public section

noncomputable section

/-! ### Linearization matrix `J = A - ν σᵀ` (`(228)`–`(245)`) -/

/-- Diagonal entries `σ_i = (1 - ρ + ρ / μ) f_i'(u_i)` of the linearization matrix `\eqref{sigma}`
evaluated at `u = infSteadyState f ρ` and `μ = infRewardRate f ρ`. -/
@[expose] def steadyStateSigma {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ : ℝ) (i : Fin m) : ℝ :=
  (1 - ρ + ρ / infRewardRate f ρ) * deriv (f i) (infSteadyState f ρ i)

theorem steadyStateSigma_def {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ : ℝ) (i : Fin m) :
    steadyStateSigma f ρ i =
      (1 - ρ + ρ / infRewardRate f ρ) * deriv (f i) (infSteadyState f ρ i) := rfl

@[simp]
lemma steadyStateSigma_apply {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ : ℝ) (i : Fin m) :
    steadyStateSigma f ρ i =
      (1 - ρ + ρ / infRewardRate f ρ) * deriv (f i) (infSteadyState f ρ i) := rfl

/-- Rank-one column vector `ν_i` from `(237)` evaluated at `u = infSteadyState f ρ` and
`μ = infRewardRate f ρ`. -/
@[expose] def steadyStateNu {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ : ℝ) (i : Fin m) : ℝ :=
  (1 - ρ + ρ / infRewardRate f ρ)⁻¹ *
    ((ρ / infRewardRate f ρ) * (f i (infSteadyState f ρ i) / infRewardRate f ρ) +
      (1 - ρ) / (m : ℝ))

theorem steadyStateNu_def {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ : ℝ) (i : Fin m) :
    steadyStateNu f ρ i =
      (1 - ρ + ρ / infRewardRate f ρ)⁻¹ *
        ((ρ / infRewardRate f ρ) * (f i (infSteadyState f ρ i) / infRewardRate f ρ) +
          (1 - ρ) / (m : ℝ)) := rfl

@[simp]
lemma steadyStateNu_apply {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ : ℝ) (i : Fin m) :
    steadyStateNu f ρ i =
      (1 - ρ + ρ / infRewardRate f ρ)⁻¹ *
        ((ρ / infRewardRate f ρ) * (f i (infSteadyState f ρ i) / infRewardRate f ρ) +
          (1 - ρ) / (m : ℝ)) := rfl

/-- Linearization matrix `J = A - ν σᵀ` from `(228)`, where `A = diag(σ)`. -/
@[expose] def linearizationMatrix {m : ℕ} (σ ν : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal σ - Matrix.vecMulVec ν σ

theorem linearizationMatrix_def {m : ℕ} (σ ν : Fin m → ℝ) :
    linearizationMatrix σ ν = Matrix.diagonal σ - Matrix.vecMulVec ν σ := rfl

@[simp]
lemma linearizationMatrix_apply {m : ℕ} (σ ν : Fin m → ℝ) (i j : Fin m) :
    linearizationMatrix σ ν i j = (if i = j then σ i else 0) - ν i * σ j := by
  simp [linearizationMatrix, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

private lemma one_sub_add_div_pos {ρ μ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hμ_pos : 0 < μ) (hμ_lt : μ < 1) :
    0 < 1 - ρ + ρ / μ := by
  have h1 : 1 ≤ 1 / μ := one_le_one_div hμ_pos (le_of_lt hμ_lt)
  have h2 : ρ ≤ ρ / μ := by
    rw [div_eq_mul_one_div]
    exact le_mul_of_one_le_right hρ.1 h1
  linarith

/-- Positivity `0 < σ_i` of the diagonal linearization entries `(240)` for `0 ≤ ρ < 1`. -/
theorem steadyStateSigma_pos {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (i : Fin m) :
    0 < steadyStateSigma f ρ i := by
  have hc : 0 < 1 - ρ + ρ / infRewardRate f ρ :=
    one_sub_add_div_pos hρ (infRewardRate_pos hm hf hρ) (infRewardRate_lt_one hm hf hρ)
  exact mul_pos hc (hf.deriv_pos i _ (le_of_lt (infSteadyState_pos hm hf hρ i)))

/-- Upper bound `σ_i < 1` on the diagonal linearization entries `\eqref{sigma}` for `0 ≤ ρ < 1`. -/
theorem steadyStateSigma_lt_one {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (i : Fin m) :
    steadyStateSigma f ρ i < 1 := by
  set u := infSteadyState f ρ
  set μ := infRewardRate f ρ
  have hu_pos : 0 < u i := infSteadyState_pos hm hf hρ i
  have hμ_pos : 0 < μ := infRewardRate_pos hm hf hρ
  have hμ_lt : μ < 1 := infRewardRate_lt_one hm hf hρ
  have hc : 0 < 1 - ρ + ρ / μ := one_sub_add_div_pos hρ hμ_pos hμ_lt
  obtain ⟨c, hc_mem, hslope⟩ := exists_hasDerivAt_eq_slope (f i) (deriv (f i)) hu_pos
    ((hf.continuousOn i).mono Set.Icc_subset_Ici_self)
    (fun x hx ↦ hf.hasDerivAt i hx.1)
  rw [hf.map_zero, sub_zero, sub_zero] at hslope
  have hslope_mul : deriv (f i) c * u i = f i (u i) := (eq_div_iff hu_pos.ne').mp hslope
  have hderiv_lt : deriv (f i) (u i) * u i < f i (u i) := by
    have hanti := (hf.strictAntiOn_deriv i) (le_of_lt hc_mem.1) (le_of_lt hu_pos) hc_mem.2
    nlinarith
  have huss := (isInfSteadyState_iff_uss hm hf ρ
    (infSteadyState_mem_probSimplex hm hf hρ)).mp (infSteadyState_spec hm hf hρ) i
  change u i = (1 - ρ + ρ / μ) * f i (u i) + (1 - ρ) / (m : ℝ) * (1 - μ) at huss
  have hrem_pos : 0 < (1 - ρ) / (m : ℝ) * (1 - μ) :=
    mul_pos (div_pos (sub_pos.mpr hρ.2) (Nat.cast_pos.mpr hm)) (sub_pos.mpr hμ_lt)
  have hprod_lt : steadyStateSigma f ρ i * u i < 1 * u i := by
    rw [steadyStateSigma_apply]
    dsimp [u, μ] at hderiv_lt huss hc ⊢
    nlinarith
  exact lt_of_mul_lt_mul_right hprod_lt (le_of_lt hu_pos)

/-- Positivity `ν_i > 0` of the rank-one entries `\eqref{nuprop}` for `0 ≤ ρ < 1`. -/
theorem steadyStateNu_pos {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (i : Fin m) :
    0 < steadyStateNu f ρ i := by
  have hu_pos : 0 < infSteadyState f ρ i := infSteadyState_pos hm hf hρ i
  have hμ_pos : 0 < infRewardRate f ρ := infRewardRate_pos hm hf hρ
  have hμ_lt : infRewardRate f ρ < 1 := infRewardRate_lt_one hm hf hρ
  have hc : 0 < 1 - ρ + ρ / infRewardRate f ρ := one_sub_add_div_pos hρ hμ_pos hμ_lt
  have hf_pos : 0 < f i (infSteadyState f ρ i) := hf.pos i hu_pos
  have h1 : 0 ≤ (ρ / infRewardRate f ρ) * (f i (infSteadyState f ρ i) / infRewardRate f ρ) :=
    mul_nonneg (div_nonneg hρ.1 (le_of_lt hμ_pos)) (div_nonneg (le_of_lt hf_pos) (le_of_lt hμ_pos))
  have h2 : 0 < (1 - ρ) / (m : ℝ) :=
    div_pos (sub_pos.mpr hρ.2) (Nat.cast_pos.mpr hm)
  rw [steadyStateNu_apply]
  exact mul_pos (inv_pos.mpr hc) (by linarith)

/-- Probability normalization `∑ i, ν_i = 1` from `\eqref{nuprop}`. -/
theorem sum_steadyStateNu {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    ∑ i : Fin m, steadyStateNu f ρ i = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hμ_pos : 0 < infRewardRate f ρ := infRewardRate_pos hm hf hρ
  have hμ_lt : infRewardRate f ρ < 1 := infRewardRate_lt_one hm hf hρ
  have hc : 0 < 1 - ρ + ρ / infRewardRate f ρ := one_sub_add_div_pos hρ hμ_pos hμ_lt
  simp only [steadyStateNu_apply, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : ∑ i : Fin m, f i (infSteadyState f ρ i) = infRewardRate f ρ := rfl
  rw [hsum, div_self hμ_pos.ne', mul_one, mul_div_cancel_left₀ (1 - ρ) hm_ne,
    add_comm (ρ / infRewardRate f ρ), inv_mul_cancel₀ hc.ne']

/-- Equation `(245)`: when `∑ i, ν_i = 1`, the all-ones row vector `1ᵀ` is a left eigenvector of
`A - ν σᵀ` with eigenvalue `0`. -/
theorem one_vecMul_linearizationMatrix {m : ℕ} (σ ν : Fin m → ℝ) (hν : ∑ i, ν i = 1) :
    (1 : Fin m → ℝ) ᵥ* linearizationMatrix σ ν = 0 := by
  ext j
  simp [Matrix.vecMul, dotProduct, linearizationMatrix_apply, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hν]

/-- Fréchet derivative `(228)` of the deterministic update map `infStep f ρ` at the steady state
`u = infSteadyState f ρ` for `0 ≤ ρ < 1`. -/
theorem hasFDerivAt_infStep {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    HasFDerivAt (infStep f ρ)
      (Matrix.toLin' (linearizationMatrix (steadyStateSigma f ρ)
        (steadyStateNu f ρ))).toContinuousLinearMap
      (infSteadyState f ρ) := by
  set u := infSteadyState f ρ
  set μ := infRewardRate f ρ
  set c := 1 - ρ + ρ / μ
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hμ_pos : 0 < μ := infRewardRate_pos hm hf hρ
  have hμ_lt : μ < 1 := infRewardRate_lt_one hm hf hρ
  have hc : 0 < c := one_sub_add_div_pos hρ hμ_pos hμ_lt
  have hcomp : ∀ j : Fin m, HasFDerivAt (fun x : Fin m → ℝ ↦ f j (x j))
      (deriv (f j) (u j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) u :=
    fun j ↦ HasDerivAt.comp_hasFDerivAt u (hf.hasDerivAt j (infSteadyState_pos hm hf hρ j))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt
  set S : (Fin m → ℝ) → ℝ := fun x ↦ ∑ j : Fin m, f j (x j)
  set dS : (Fin m → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin m, deriv (f j) (u j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j
  have hS : HasFDerivAt S dS u := by
    simpa [S, dS] using HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hcomp j
  have hSu : S u = μ := rfl
  have hS_ne : ∀ᶠ x in nhds u, S x ≠ 0 :=
    hS.continuousAt.eventually_ne (by rw [hSu]; exact hμ_pos.ne')
  have hev : infStep f ρ =ᶠ[nhds u] fun x i ↦
      (1 - ρ + ρ / S x) * f i (x i) + (1 - ρ) / (m : ℝ) * (1 - S x) := by
    filter_upwards [hS_ne] with x hx
    ext i
    rw [infStep_apply]
    dsimp [S] at hx ⊢
    field_simp [hx, hm_ne]
    ring
  have hinv : HasFDerivAt (fun x ↦ (S x)⁻¹) ((-(S u ^ 2)⁻¹) • dS) u :=
    HasDerivAt.comp_hasFDerivAt u (hasDerivAt_inv (by rw [hSu]; exact hμ_pos.ne')) hS
  have hcoeff : HasFDerivAt (fun x ↦ 1 - ρ + ρ / S x)
      ((0 : (Fin m → ℝ) →L[ℝ] ℝ) + ρ • ((-(S u ^ 2)⁻¹) • dS)) u := by
    convert (hasFDerivAt_const (1 - ρ) u).add (hinv.const_mul ρ) using 1
    ext x; simp [div_eq_mul_inv]
  have htail : HasFDerivAt (fun x ↦ (1 - ρ) / (m : ℝ) * (1 - S x))
      (((1 - ρ) / (m : ℝ)) • ((0 : (Fin m → ℝ) →L[ℝ] ℝ) - dS)) u :=
    ((hasFDerivAt_const (1 : ℝ) u).sub hS).const_mul ((1 - ρ) / (m : ℝ))
  have hcoord : ∀ i : Fin m, HasFDerivAt
      (fun x : Fin m → ℝ ↦ (1 - ρ + ρ / S x) * f i (x i) + (1 - ρ) / (m : ℝ) * (1 - S x))
      (((1 - ρ + ρ / S u) •
          (deriv (f i) (u i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) +
        f i (u i) • ((0 : (Fin m → ℝ) →L[ℝ] ℝ) + ρ • ((-(S u ^ 2)⁻¹) • dS))) +
        ((1 - ρ) / (m : ℝ)) • ((0 : (Fin m → ℝ) →L[ℝ] ℝ) - dS)) u := fun i ↦
    (hcoeff.mul (hcomp i)).add htail
  have hlin_entry : ∀ i j : Fin m,
      linearizationMatrix (steadyStateSigma f ρ) (steadyStateNu f ρ) i j =
        (if i = j then c * deriv (f i) (u i) else 0) -
          ((ρ / μ ^ 2) * f i (u i) + (1 - ρ) / (m : ℝ)) * deriv (f j) (u j) := by
    intro i j
    simp only [linearizationMatrix_apply, steadyStateSigma_apply, steadyStateNu_apply]
    change (if i = j then c * deriv (f i) (u i) else 0) -
      c⁻¹ * ((ρ / μ) * (f i (u i) / μ) + (1 - ρ) / (m : ℝ)) * (c * deriv (f j) (u j)) = _
    split_ifs <;> field_simp [hc.ne', hμ_pos.ne', hm_ne]
  have hpi := hasFDerivAt_pi.mpr hcoord
  refine (hpi.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v i
  simp only [ContinuousLinearMap.coe_pi', add_apply, smul_apply, sub_apply, zero_apply,
    ContinuousLinearMap.proj_apply, sum_apply, smul_eq_mul, dS,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    hlin_entry, hSu, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  have hsum1 : (∑ x : Fin m, if i = x then c * deriv (f i) (u i) * v x else 0) =
      c * deriv (f i) (u i) * v i := by simp
  have hsum2 : (∑ x : Fin m,
      ((ρ / μ ^ 2) * f i (u i) + (1 - ρ) / (m : ℝ)) * deriv (f x) (u x) * v x) =
      ((ρ / μ ^ 2) * f i (u i) + (1 - ρ) / (m : ℝ)) * ∑ x : Fin m, deriv (f x) (u x) * v x := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hsum1, hsum2]
  dsimp [c]
  ring

/-! ### Diagonal similarity transform & spectral bounds (`(248)`–`(272)`) -/

/-- Diagonal similarity matrix `Q = diag((ν_i / σ_i)^{1/2})` from `(248)`. -/
@[expose] def symmetrizerMatrix {m : ℕ} (σ ν : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (ν i / σ i))

theorem symmetrizerMatrix_def {m : ℕ} (σ ν : Fin m → ℝ) :
    symmetrizerMatrix σ ν = Matrix.diagonal (fun i ↦ Real.sqrt (ν i / σ i)) := rfl

@[simp]
lemma symmetrizerMatrix_apply {m : ℕ} (σ ν : Fin m → ℝ) (i j : Fin m) :
    symmetrizerMatrix σ ν i j = if i = j then Real.sqrt (ν i / σ i) else 0 := by
  simp [symmetrizerMatrix, Matrix.diagonal_apply]

/-- Inverse similarity matrix `Q⁻¹ = diag((σ_i / ν_i)^{1/2})`. -/
@[expose] def symmetrizerInvMatrix {m : ℕ} (σ ν : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (σ i / ν i))

theorem symmetrizerInvMatrix_def {m : ℕ} (σ ν : Fin m → ℝ) :
    symmetrizerInvMatrix σ ν = Matrix.diagonal (fun i ↦ Real.sqrt (σ i / ν i)) := rfl

@[simp]
lemma symmetrizerInvMatrix_apply {m : ℕ} (σ ν : Fin m → ℝ) (i j : Fin m) :
    symmetrizerInvMatrix σ ν i j = if i = j then Real.sqrt (σ i / ν i) else 0 := by
  simp [symmetrizerInvMatrix, Matrix.diagonal_apply]

/-- Symmetrized rank-one vector `α_i = √(ν_i σ_i)` from `(257)`. -/
@[expose] def symmAlpha {m : ℕ} (σ ν : Fin m → ℝ) (i : Fin m) : ℝ :=
  Real.sqrt (ν i * σ i)

theorem symmAlpha_def {m : ℕ} (σ ν : Fin m → ℝ) (i : Fin m) :
    symmAlpha σ ν i = Real.sqrt (ν i * σ i) := rfl

@[simp]
lemma symmAlpha_apply {m : ℕ} (σ ν : Fin m → ℝ) (i : Fin m) :
    symmAlpha σ ν i = Real.sqrt (ν i * σ i) := rfl

/-- Symmetrized Jacobian `A - α αᵀ` from `(257)`. -/
@[expose] def symmLinearization {m : ℕ} (σ ν : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal σ - Matrix.vecMulVec (symmAlpha σ ν) (symmAlpha σ ν)

theorem symmLinearization_def {m : ℕ} (σ ν : Fin m → ℝ) :
    symmLinearization σ ν =
      Matrix.diagonal σ - Matrix.vecMulVec (symmAlpha σ ν) (symmAlpha σ ν) := rfl

@[simp]
lemma symmLinearization_apply {m : ℕ} (σ ν : Fin m → ℝ) (i j : Fin m) :
    symmLinearization σ ν i j = (if i = j then σ i else 0) - symmAlpha σ ν i * symmAlpha σ ν j := by
  simp [symmLinearization, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- Left inverse identity `Q⁻¹ Q = I`. -/
theorem symmetrizerInv_mul_symmetrizer {m : ℕ} {σ ν : Fin m → ℝ}
    (hσ : ∀ i, 0 < σ i) (hν : ∀ i, 0 < ν i) :
    symmetrizerInvMatrix σ ν * symmetrizerMatrix σ ν = 1 := by
  rw [symmetrizerInvMatrix_def, symmetrizerMatrix_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  ext i
  rw [← Real.sqrt_mul (div_nonneg (le_of_lt (hσ i)) (le_of_lt (hν i))),
    div_mul_div_cancel₀ (hν i).ne', div_self (hσ i).ne', Real.sqrt_one]

/-- Right inverse identity `Q Q⁻¹ = I`. -/
theorem symmetrizer_mul_symmetrizerInv {m : ℕ} {σ ν : Fin m → ℝ}
    (hσ : ∀ i, 0 < σ i) (hν : ∀ i, 0 < ν i) :
    symmetrizerMatrix σ ν * symmetrizerInvMatrix σ ν = 1 := by
  rw [symmetrizerInvMatrix_def, symmetrizerMatrix_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  ext i
  rw [← Real.sqrt_mul (div_nonneg (le_of_lt (hν i)) (le_of_lt (hσ i))),
    div_mul_div_cancel₀ (hσ i).ne', div_self (hν i).ne', Real.sqrt_one]

/-- Similarity conjugation `(257)`: `Q⁻¹ (A - ν σᵀ) Q = A - α αᵀ`. -/
theorem symmetrizer_conj {m : ℕ} {σ ν : Fin m → ℝ}
    (hσ : ∀ i, 0 < σ i) (hν : ∀ i, 0 < ν i) :
    symmetrizerInvMatrix σ ν * linearizationMatrix σ ν * symmetrizerMatrix σ ν =
      symmLinearization σ ν := by
  ext i j
  simp only [symmetrizerInvMatrix_def, symmetrizerMatrix_def, linearizationMatrix_def,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply, symmLinearization_apply, symmAlpha_apply]
  have hdiag : Real.sqrt (σ i / ν i) * (if i = j then σ i else 0) * Real.sqrt (ν j / σ j) =
      if i = j then σ i else 0 := by
    split_ifs with hij
    · subst hij
      have h1 : Real.sqrt (σ i / ν i) * Real.sqrt (ν i / σ i) = 1 := by
        rw [← Real.sqrt_mul (div_nonneg (le_of_lt (hσ i)) (le_of_lt (hν i))),
          div_mul_div_cancel₀ (hν i).ne', div_self (hσ i).ne', Real.sqrt_one]
      calc
        Real.sqrt (σ i / ν i) * σ i * Real.sqrt (ν i / σ i)
            = (Real.sqrt (σ i / ν i) * Real.sqrt (ν i / σ i)) * σ i := by ring
        _ = σ i := by rw [h1, one_mul]
    · ring
  have hrank : Real.sqrt (σ i / ν i) * (ν i * σ j) * Real.sqrt (ν j / σ j) =
      Real.sqrt (ν i * σ i) * Real.sqrt (ν j * σ j) := by
    have hνi_ne : Real.sqrt (ν i) ≠ 0 := (Real.sqrt_pos.mpr (hν i)).ne'
    have hσj_ne : Real.sqrt (σ j) ≠ 0 := (Real.sqrt_pos.mpr (hσ j)).ne'
    calc
      Real.sqrt (σ i / ν i) * (ν i * σ j) * Real.sqrt (ν j / σ j)
          = (Real.sqrt (σ i) / Real.sqrt (ν i)) *
              (Real.sqrt (ν i) ^ 2 * Real.sqrt (σ j) ^ 2) *
              (Real.sqrt (ν j) / Real.sqrt (σ j)) := by
            rw [Real.sqrt_div (le_of_lt (hσ i)), Real.sqrt_div (le_of_lt (hν j)),
              Real.sq_sqrt (le_of_lt (hν i)), Real.sq_sqrt (le_of_lt (hσ j))]
      _ = (Real.sqrt (ν i) * Real.sqrt (σ i)) * (Real.sqrt (ν j) * Real.sqrt (σ j)) := by
            field_simp [hνi_ne, hσj_ne]
      _ = Real.sqrt (ν i * σ i) * Real.sqrt (ν j * σ j) := by
            rw [Real.sqrt_mul (le_of_lt (hν i)), Real.sqrt_mul (le_of_lt (hν j))]
  rw [mul_sub, sub_mul, hdiag, hrank]

/-- Real symmetry of `A - α αᵀ`. -/
theorem symmLinearization_isSymm {m : ℕ} (σ ν : Fin m → ℝ) :
    (symmLinearization σ ν).IsSymm := by
  ext i j
  simp only [symmLinearization_apply, Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; ring
  · simp [hij, Ne.symm hij, mul_comm]

private lemma symmLinearization_quadForm_eq {m : ℕ} (σ ν x : Fin m → ℝ) :
    dotProduct x (symmLinearization σ ν *ᵥ x) =
      (∑ i : Fin m, σ i * x i ^ 2) - (∑ i : Fin m, symmAlpha σ ν i * x i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, symmLinearization_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, mul_sub]
  have h1 : (∑ i : Fin m, x i * ∑ j : Fin m, if i = j then σ i * x j else 0) =
      ∑ i : Fin m, σ i * x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
    ring
  have h2 : (∑ i : Fin m, x i * ∑ j : Fin m, symmAlpha σ ν i * symmAlpha σ ν j * x j) =
      (∑ i : Fin m, symmAlpha σ ν i * x i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]

/-- Positive semi-definiteness `(263)`–`(265)` of `A - α αᵀ` when `σ ≥ 0`, `ν ≥ 0`, and
`∑ i, ν_i = 1`. -/
theorem symmLinearization_quadForm_nonneg {m : ℕ} {σ ν : Fin m → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hν : ∀ i, 0 ≤ ν i) (hν_sum : ∑ i, ν i = 1) (x : Fin m → ℝ) :
    0 ≤ dotProduct x (symmLinearization σ ν *ᵥ x) := by
  rw [symmLinearization_quadForm_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin m ↦ Real.sqrt (ν i)) (fun i : Fin m ↦ Real.sqrt (σ i) * x i)
  have hlhs : ∑ i : Fin m, Real.sqrt (ν i) * (Real.sqrt (σ i) * x i) =
      ∑ i : Fin m, symmAlpha σ ν i * x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [symmAlpha_apply, Real.sqrt_mul (hν i), mul_assoc]
  have hrhs1 : ∑ i : Fin m, Real.sqrt (ν i) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hν _)]
    exact hν_sum
  have hrhs2 : ∑ i : Fin m, (Real.sqrt (σ i) * x i) ^ 2 = ∑ i : Fin m, σ i * x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hσ i)]
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  linarith

/-- Quadratic upper bound `(270)` by `σ_max = max_i σ_i`. -/
theorem symmLinearization_quadForm_le_sup {m : ℕ} (hm : 0 < m) (σ ν x : Fin m → ℝ) :
    dotProduct x (symmLinearization σ ν *ᵥ x) ≤
      (Finset.univ.sup' (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hm) σ) *
        dotProduct x x := by
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hm
  rw [symmLinearization_quadForm_eq]
  have hsq_nn : 0 ≤ (∑ i : Fin m, symmAlpha σ ν i * x i) ^ 2 := sq_nonneg _
  have hsum_le : ∑ i : Fin m, σ i * x i ^ 2 ≤
      ∑ i : Fin m, (Finset.univ.sup' huniv σ) * (x i * x i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' σ (Finset.mem_univ i)) (sq_nonneg (x i))
  rw [dotProduct, Finset.mul_sum]
  linarith

/-- Spectral bounds `(272)`: every real eigenvalue `z` of `A - ν σᵀ` satisfies
`0 ≤ z ≤ max_i σ_i`. -/
theorem eigenvalue_bounds_linearizationMatrix {m : ℕ} (hm : 0 < m) {σ ν : Fin m → ℝ}
    (hσ : ∀ i, 0 < σ i) (hν : ∀ i, 0 < ν i) (hν_sum : ∑ i, ν i = 1)
    {z : ℝ} {v : Fin m → ℝ} (hv : v ≠ 0) (heig : linearizationMatrix σ ν *ᵥ v = z • v) :
    0 ≤ z ∧ z ≤
      Finset.univ.sup' (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hm) σ := by
  set x := symmetrizerInvMatrix σ ν *ᵥ v
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hv
    calc
      v = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (symmetrizerMatrix σ ν * symmetrizerInvMatrix σ ν) *ᵥ v := by
        rw [symmetrizer_mul_symmetrizerInv hσ hν]
      _ = symmetrizerMatrix σ ν *ᵥ x := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hx0, Matrix.mulVec_zero]
  have hxx_pos : 0 < dotProduct x x := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx_ne
    rw [dotProduct]
    refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hsymm_eig : symmLinearization σ ν *ᵥ x = z • x := by
    calc
      symmLinearization σ ν *ᵥ x
          = (symmetrizerInvMatrix σ ν * linearizationMatrix σ ν *
              symmetrizerMatrix σ ν) *ᵥ (symmetrizerInvMatrix σ ν *ᵥ v) := by
            rw [symmetrizer_conj hσ hν]
      _ = (symmetrizerInvMatrix σ ν * linearizationMatrix σ ν *
            (symmetrizerMatrix σ ν * symmetrizerInvMatrix σ ν)) *ᵥ v := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = symmetrizerInvMatrix σ ν *ᵥ (linearizationMatrix σ ν *ᵥ v) := by
          rw [symmetrizer_mul_symmetrizerInv hσ hν, Matrix.mul_one, Matrix.mulVec_mulVec]
      _ = z • x := by
          rw [heig, Matrix.mulVec_smul]
  have hquad : dotProduct x (symmLinearization σ ν *ᵥ x) = z * dotProduct x x := by
    rw [hsymm_eig, dotProduct_smul, smul_eq_mul]
  have hlow := symmLinearization_quadForm_nonneg (fun i ↦ le_of_lt (hσ i))
    (fun i ↦ le_of_lt (hν i)) hν_sum x
  have hhigh := symmLinearization_quadForm_le_sup hm σ ν x
  rw [hquad] at hlow hhigh
  exact ⟨nonneg_of_mul_nonneg_left hlow hxx_pos, le_of_mul_le_mul_right hhigh hxx_pos⟩

/-- Local linear stability `(272)` at the unique steady state for `0 ≤ ρ < 1`: every real
eigenvalue `z` of the Jacobian `J = A - ν σᵀ` satisfies `0 ≤ z < 1`. -/
theorem steadyState_eigenvalue_bounds {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    {z : ℝ} {v : Fin m → ℝ} (hv : v ≠ 0)
    (heig : linearizationMatrix (steadyStateSigma f ρ) (steadyStateNu f ρ) *ᵥ v = z • v) :
    0 ≤ z ∧ z < 1 := by
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hm
  have hb := eigenvalue_bounds_linearizationMatrix hm
    (steadyStateSigma_pos hm hf hρ) (steadyStateNu_pos hm hf hρ) (sum_steadyStateNu hm hf hρ)
    hv heig
  have hsup_lt : Finset.univ.sup' huniv (steadyStateSigma f ρ) < 1 :=
    (Finset.sup'_lt_iff huniv).mpr fun i _ ↦ steadyStateSigma_lt_one hm hf hρ i
  exact ⟨hb.1, lt_of_le_of_lt hb.2 hsup_lt⟩

/-! ### Secular equation & eigenvalue interlacing (`(275)`–`(285)`) -/

/-- Secular function `1 - ⟨(A - z I)⁻¹ ν, σ⟩ = 1 + ∑ i, (ν_i σ_i) / (z - σ_i)` from `(278)`
(printed with a minus sign in `(283)` of `arXiv:2308.00298v1` due to `σ_i - z = -(z - σ_i)`). -/
@[expose] def secularFn {m : ℕ} (σ ν : Fin m → ℝ) (z : ℝ) : ℝ :=
  1 + ∑ i : Fin m, (ν i * σ i) / (z - σ i)

theorem secularFn_def {m : ℕ} (σ ν : Fin m → ℝ) (z : ℝ) :
    secularFn σ ν z = 1 + ∑ i : Fin m, (ν i * σ i) / (z - σ i) := rfl

@[simp]
lemma secularFn_apply {m : ℕ} (σ ν : Fin m → ℝ) (z : ℝ) :
    secularFn σ ν z = 1 + ∑ i : Fin m, (ν i * σ i) / (z - σ i) := rfl

/-- Determinant factorization `(278)`: for any `z` outside `{σ_i}`,
`det(A - ν σᵀ - z I) = (∏ i, (σ_i - z)) * secularFn σ ν z`. -/
theorem det_linearizationMatrix_sub_scalar {m : ℕ} (σ ν : Fin m → ℝ) {z : ℝ}
    (hz : ∀ i : Fin m, z ≠ σ i) :
    (linearizationMatrix σ ν - z • (1 : Matrix (Fin m) (Fin m) ℝ)).det =
      (∏ i : Fin m, (σ i - z)) * secularFn σ ν z := by
  have hmat : linearizationMatrix σ ν - z • (1 : Matrix (Fin m) (Fin m) ℝ) =
      Matrix.diagonal (fun i ↦ σ i - z) - Matrix.vecMulVec ν σ := by
    ext i j
    simp only [Matrix.sub_apply, linearizationMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    split_ifs <;> ring
  rw [hmat, Matrix.det_diagonal_sub_vecMulVec, secularFn_apply, mul_add, mul_one, sub_eq_add_neg,
    ← Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiz : σ i - z ≠ 0 := sub_ne_zero.mpr (hz i).symm
  have hzi : z - σ i ≠ 0 := sub_ne_zero.mpr (hz i)
  have hprod : ∏ j : Fin m, (σ j - z) =
      (σ i - z) * ∏ j ∈ Finset.univ.erase i, (σ j - z) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ σ j - z) (Finset.mem_univ i)).symm
  rw [hprod]
  field_simp [hiz, hzi]
  ring

private lemma continuousOn_finset_sum_Ioo {m : ℕ} (t : Finset (Fin m)) (g : Fin m → ℝ → ℝ)
    (a b : ℝ) (hg : ∀ i ∈ t, ContinuousOn (g i) (Set.Ioo a b)) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, g i x) (Set.Ioo a b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    exact (hg c (Finset.mem_insert_self c s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Eigenvalue interlacing `(285)`: when `σ_1 > σ_2 > ⋯ > σ_m > 0` and `ν_i > 0`, the secular
equation `secularFn σ ν z = 0` has a unique root in each open interval `(σ_{k+1}, σ_k)`. -/
theorem existsUnique_root_secularFn_Ioo {m : ℕ} {σ ν : Fin m → ℝ}
    (hσ : ∀ i : Fin m, 0 < σ i) (hν : ∀ i : Fin m, 0 < ν i) (hanti : StrictAnti σ)
    (k : Fin m) (hk : k.1 + 1 < m) :
    ∃! z ∈ Set.Ioo (σ ⟨k.1 + 1, hk⟩) (σ k), secularFn σ ν z = 0 := by
  let k' : Fin m := ⟨k.1 + 1, hk⟩
  have hkk' : k < k' := Nat.lt_succ_self k.1
  have hσ_gap : σ k' < σ k := hanti hkk'
  have hno_pole : ∀ z ∈ Set.Ioo (σ k') (σ k), ∀ i : Fin m, z ≠ σ i := by
    intro z hz i hzi
    rcases le_or_gt i k with hik | hki
    · exact not_lt_of_ge (hanti.antitone hik) (hzi ▸ hz.2)
    · have hk'i : k' ≤ i := Nat.succ_le_of_lt hki
      exact not_lt_of_ge (hanti.antitone hk'i) (hzi ▸ hz.1)
  have hsec_anti : StrictAntiOn (secularFn σ ν) (Set.Ioo (σ k') (σ k)) := by
    intro z₁ hz₁ z₂ hz₂ hlt
    simp only [secularFn_apply, add_lt_add_iff_left]
    refine Finset.sum_lt_sum_of_nonempty ⟨k, Finset.mem_univ k⟩ fun i _ ↦ ?_
    have hc_pos : 0 < ν i * σ i := mul_pos (hν i) (hσ i)
    have hsame_sign : 0 < (z₁ - σ i) * (z₂ - σ i) := by
      rcases le_or_gt i k with hik | hki
      · have hσk_le : σ k ≤ σ i := hanti.antitone hik
        exact mul_pos_of_neg_of_neg (by linarith [hz₁.2]) (by linarith [hz₂.2])
      · have hk'i : k' ≤ i := Nat.succ_le_of_lt hki
        have hσ_le : σ i ≤ σ k' := hanti.antitone hk'i
        exact mul_pos (by linarith [hz₁.1]) (by linarith [hz₂.1])
    have hd1 : z₁ - σ i ≠ 0 := sub_ne_zero.mpr (hno_pole z₁ hz₁ i)
    have hd2 : z₂ - σ i ≠ 0 := sub_ne_zero.mpr (hno_pole z₂ hz₂ i)
    rw [← sub_pos]
    have hid : (ν i * σ i) / (z₁ - σ i) - (ν i * σ i) / (z₂ - σ i) =
        (ν i * σ i) * (z₂ - z₁) / ((z₁ - σ i) * (z₂ - σ i)) := by
      field_simp [hd1, hd2]; ring
    rw [hid]
    exact div_pos (mul_pos hc_pos (sub_pos.mpr hlt)) hsame_sign
  have hcont : ContinuousOn (secularFn σ ν) (Set.Ioo (σ k') (σ k)) := by
    change ContinuousOn (fun x ↦ 1 + ∑ i : Fin m, (ν i * σ i) / (x - σ i)) (Set.Ioo (σ k') (σ k))
    refine continuousOn_const.add (continuousOn_finset_sum_Ioo Finset.univ _ _ _ fun i _ z hz ↦ ?_)
    exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (hno_pole z hz i))).continuousWithinAt
  let δ₀ : ℝ := (σ k - σ k') / 2
  have hδ₀_pos : 0 < δ₀ := half_pos (sub_pos.mpr hσ_gap)
  let M₁ : ℝ := 1 + ∑ i ∈ Finset.univ.erase k', (ν i * σ i) / min δ₀ |σ k' - σ i|
  have hM₁_ge_one : 1 ≤ M₁ := by
    dsimp [M₁]
    linarith [Finset.sum_nonneg (s := Finset.univ.erase k') fun i hi ↦ by
      have hne : σ k' ≠ σ i := fun h ↦ (Finset.ne_of_mem_erase hi).symm (hanti.injective h)
      exact div_nonneg (mul_nonneg (le_of_lt (hν i)) (le_of_lt (hσ i)))
        (le_of_lt (lt_min hδ₀_pos (abs_pos.mpr (sub_ne_zero.mpr hne))))]
  let ε₁ : ℝ := min δ₀ ((ν k' * σ k') / (2 * M₁))
  have hε₁_pos : 0 < ε₁ := lt_min hδ₀_pos
    (div_pos (mul_pos (hν k') (hσ k')) (by linarith))
  let a : ℝ := σ k' + ε₁
  have ha_mem : a ∈ Set.Ioo (σ k') (σ k) := by
    dsimp [a, δ₀] at *
    have hε₁_le : ε₁ ≤ (σ k - σ k') / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have hfa_pos : 0 < secularFn σ ν a := by
    rw [secularFn_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k')]
    have hmain : 2 * M₁ ≤ (ν k' * σ k') / (a - σ k') := by
      have ha_sub : a - σ k' = ε₁ := by dsimp [a]; ring
      rw [ha_sub, le_div_iff₀ hε₁_pos]
      have hle := min_le_right δ₀ ((ν k' * σ k') / (2 * M₁))
      have := (le_div_iff₀ (by linarith : 0 < 2 * M₁)).mp hle
      linarith
    have herase : -(∑ i ∈ Finset.univ.erase k', (ν i * σ i) / min δ₀ |σ k' - σ i|) ≤
        ∑ i ∈ Finset.univ.erase k', (ν i * σ i) / (a - σ i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik' : i ≠ k' := Finset.ne_of_mem_erase hi
      have hmin_pos : 0 < min δ₀ |σ k' - σ i| :=
        lt_min hδ₀_pos (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hik'.symm (hanti.injective h)))
      have hc_nn : 0 ≤ ν i * σ i := mul_nonneg (le_of_lt (hν i)) (le_of_lt (hσ i))
      rcases lt_or_gt_of_ne hik' with hlt_i | hgt_i
      · have hik : i ≤ k := Nat.le_of_lt_succ hlt_i
        have hσk_le : σ k ≤ σ i := hanti.antitone hik
        have hε₁_le : ε₁ ≤ δ₀ := min_le_left _ _
        have hden_ge : min δ₀ |σ k' - σ i| ≤ σ i - a := by
          refine le_trans (min_le_left _ _) ?_
          dsimp [a, δ₀] at hε₁_le ⊢
          linarith
        have hdiv_le : (ν i * σ i) / (σ i - a) ≤ (ν i * σ i) / min δ₀ |σ k' - σ i| :=
          div_le_div_of_nonneg_left hc_nn hmin_pos hden_ge
        have hneg_eq : (ν i * σ i) / (a - σ i) = -((ν i * σ i) / (σ i - a)) := by
          have h1 : σ i - a ≠ 0 := by linarith
          have h2 : a - σ i ≠ 0 := by linarith
          field_simp [h1, h2]
          ring
        linarith
      · have hσ_le : σ i ≤ σ k' := hanti.antitone (le_of_lt hgt_i)
        have hden_pos : 0 < a - σ i := by linarith [ha_mem.1]
        have hterm_nn : 0 ≤ (ν i * σ i) / (a - σ i) := div_nonneg hc_nn (le_of_lt hden_pos)
        have hbound_nn : 0 ≤ (ν i * σ i) / min δ₀ |σ k' - σ i| :=
          div_nonneg hc_nn (le_of_lt hmin_pos)
        linarith
    dsimp [M₁] at hmain
    linarith
  let M₂ : ℝ := 1 + ∑ i ∈ Finset.univ.erase k, (ν i * σ i) / min δ₀ |σ k - σ i|
  have hM₂_ge_one : 1 ≤ M₂ := by
    dsimp [M₂]
    linarith [Finset.sum_nonneg (s := Finset.univ.erase k) fun i hi ↦ by
      have hne : σ k ≠ σ i := fun h ↦ (Finset.ne_of_mem_erase hi).symm (hanti.injective h)
      exact div_nonneg (mul_nonneg (le_of_lt (hν i)) (le_of_lt (hσ i)))
        (le_of_lt (lt_min hδ₀_pos (abs_pos.mpr (sub_ne_zero.mpr hne))))]
  let ε₂ : ℝ := min δ₀ ((ν k * σ k) / (2 * M₂))
  have hε₂_pos : 0 < ε₂ := lt_min hδ₀_pos
    (div_pos (mul_pos (hν k) (hσ k)) (by linarith))
  let b : ℝ := σ k - ε₂
  have hb_mem : b ∈ Set.Ioo (σ k') (σ k) := by
    dsimp [b, δ₀] at *
    have hε₂_le : ε₂ ≤ (σ k - σ k') / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have hfb_neg : secularFn σ ν b < 0 := by
    rw [secularFn_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hmain : (ν k * σ k) / (b - σ k) ≤ -(2 * M₂) := by
      have hneg_eq : (ν k * σ k) / (b - σ k) = -((ν k * σ k) / ε₂) := by
        dsimp [b]
        field_simp [hε₂_pos.ne']
        ring
      rw [hneg_eq, neg_le_neg_iff, le_div_iff₀ hε₂_pos]
      have hle := min_le_right δ₀ ((ν k * σ k) / (2 * M₂))
      have := (le_div_iff₀ (by linarith : 0 < 2 * M₂)).mp hle
      linarith
    have herase : ∑ i ∈ Finset.univ.erase k, (ν i * σ i) / (b - σ i) ≤
        ∑ i ∈ Finset.univ.erase k, (ν i * σ i) / min δ₀ |σ k - σ i| := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      have hmin_pos : 0 < min δ₀ |σ k - σ i| :=
        lt_min hδ₀_pos (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hik.symm (hanti.injective h)))
      have hc_nn : 0 ≤ ν i * σ i := mul_nonneg (le_of_lt (hν i)) (le_of_lt (hσ i))
      rcases lt_or_gt_of_ne hik with hlt_i | hgt_i
      · have hσk_le : σ k ≤ σ i := hanti.antitone (le_of_lt hlt_i)
        have hterm_np : (ν i * σ i) / (b - σ i) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos hc_nn (by linarith [hb_mem.2])
        have hbound_nn : 0 ≤ (ν i * σ i) / min δ₀ |σ k - σ i| :=
          div_nonneg hc_nn (le_of_lt hmin_pos)
        linarith
      · have hk'i : k' ≤ i := Nat.succ_le_of_lt hgt_i
        have hσ_le : σ i ≤ σ k' := hanti.antitone hk'i
        have hε₂_le : ε₂ ≤ δ₀ := min_le_left _ _
        have hden_ge : min δ₀ |σ k - σ i| ≤ b - σ i := by
          refine le_trans (min_le_left _ _) ?_
          dsimp [b, δ₀] at hε₂_le ⊢
          linarith
        exact div_le_div_of_nonneg_left hc_nn hmin_pos hden_ge
    dsimp [M₂] at hmain
    linarith
  have hab : a ≤ b := by
    have hε₁_le : ε₁ ≤ δ₀ := min_le_left _ _
    have hε₂_le : ε₂ ≤ δ₀ := min_le_left _ _
    dsimp [a, b, δ₀] at hε₁_le hε₂_le ⊢
    linarith
  have hsub_Icc : Set.Icc a b ⊆ Set.Ioo (σ k') (σ k) := fun z hz ↦
    ⟨lt_of_lt_of_le ha_mem.1 hz.1, lt_of_le_of_lt hz.2 hb_mem.2⟩
  obtain ⟨z₀, hz₀_Icc, hz₀_eq⟩ := intermediate_value_Icc' hab (hcont.mono hsub_Icc)
    ⟨le_of_lt hfb_neg, le_of_lt hfa_pos⟩
  exact ⟨z₀, ⟨hsub_Icc hz₀_Icc, hz₀_eq⟩, fun z ⟨hz_mem, hz_eq⟩ ↦
    hsec_anti.injOn hz_mem (hsub_Icc hz₀_Icc) (hz_eq.trans hz₀_eq.symm)⟩

end

end

end Papers.arxiv_2308_00298
