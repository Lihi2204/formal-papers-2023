module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wei Kang, Liang Xu, and Hong Zhou, "A Surrogate Data Assimilation Model for the Estimation of
Dynamical System in a Limited Area", arXiv:2307.07178 (v1), https://arxiv.org/abs/2307.07178v1.
Original paper copyright (c) 2023 Wei Kang, Liang Xu, and Hong Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2307_07178.BurgersDiscretization
public import Papers.arxiv_2307_07178.LinearObservability

import Mathlib.Algebra.Order.Star.Real

/-!
# Nonlinear Empirical Observability Gramian, Effective Subspaces, and Effective Regions

This module formalizes Section 2.3, Section 3 Definition 2, and the Section 4.1 estimator
comparison criterion of Wei Kang, Liang Xu, and Hong Zhou, *A Surrogate Data Assimilation Model
for the Estimation of Dynamical System in a Limited Area* (`arXiv:2307.07178v1`):

1. **Nonlinear discrete-time systems and $\epsilon$-indistinguishability**: trajectories
   `IsNonlinearOrbitUpTo` of $u(k + 1) = f(u(k))$ and sensor $\epsilon$-indistinguishability
   `AreNonlinearEpsIndistinguishable` under nonlinear observation maps $h : \mathbb{R}^n \to
   \mathbb{R}^m$.
2. **Finite-difference sensitivities and empirical observability Gramian**: perturbed trajectories
   `perturbedOrbit` starting from $u_0 + \eta e_i$, output sensitivity matrices
   `empiricalOutputSensitivity`, positive semidefinite empirical observability Gramians
   `empiricalObsGramian` indexed by subsets $\mathcal{I} \subseteq n$, empirical readout gradients
   `empiricalReadoutRow`, exact recovery of the linear `windowObsGramian` when $(f, h, w)$ are
   linear, and empirical observability and predictability radii `empiricalObsRadius` and
   `empiricalPredictabilityRadius`.
3. **Effective subspaces, effective regions, and estimator error bounds**: principal-submatrix
   restriction under index enlargement $\mathcal{I} \subseteq \mathcal{J}$, exact invariance
   `empiricalObsRadius_eq_of_decoupled` when variables outside $\mathcal{I}$ have zero sensitivity,
   `IsEffectiveSubspace` and `IsEffectiveRegion`, estimator error comparison predicates
   `OutperformsWorstIndistinguishable` and `IsInadequateEstimator`, and a nonlinear `Fin 2` witness
   exhibiting genuine state-dependent coupling.

## Main declarations

* `IsNonlinearOrbitUpTo`, `AreNonlinearEpsIndistinguishable`, `perturbedOrbit`,
  `empiricalOutputSensitivity`, `empiricalObsGramian`, `posSemidef_empiricalObsGramian`,
  `dotProduct_empiricalObsGramian_mulVec`, `empiricalReadoutRow`.
* `empiricalObsGramian_linear_univ_eq`, `empiricalReadoutRow_linear_univ_eq`,
  `empiricalObsRadius`, `sq_empiricalObsRadius_eq_sum`, `empiricalPredictabilityRadius`.
* `empiricalObsGramian_submatrix_of_subset`, `empiricalObsRadius_eq_of_decoupled`,
  `IsEffectiveSubspace`, `IsEffectiveRegion`, `isEffectiveSubspace_of_decoupled`,
  `OutperformsWorstIndistinguishable`, `IsInadequateEstimator`,
  `fin2_nonlinear_empiricalObsGramian_coupling_witness`.

## Source correspondence

From `main_SurrogateDA_1.tex` (`arXiv:2307.07178v1`):
* `\label{eq_sys}` (lines 97–105), `\label{sec_nonlinear}` (lines 333–352), `\label{eq_empiricalG}`:
  `IsNonlinearOrbitUpTo`, `AreNonlinearEpsIndistinguishable`, `perturbedOrbit`,
  `empiricalOutputSensitivity`, `empiricalObsGramian`, `posSemidef_empiricalObsGramian`,
  `empiricalReadoutRow`, `empiricalObsGramian_linear_univ_eq`, `empiricalObsRadius`,
  `sq_empiricalObsRadius_eq_sum`.
* `\label{sec_obs_effective}` Definition 2 (lines 413–417): `empiricalObsRadius_eq_of_decoupled`,
  `IsEffectiveSubspace`, `IsEffectiveRegion`, `isEffectiveSubspace_of_decoupled`.
* Section 4.1 (line 472) and Section 5 (line 701): `OutperformsWorstIndistinguishable`,
  `IsInadequateEstimator`, `empiricalPredictabilityRadius`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix NumericalAnalysis WithLp
open scoped Matrix

namespace Papers.arxiv_2307_07178

/-! ### 1. Nonlinear Discrete-Time Trajectories and Indistinguishability -/

section NonlinearOrbits

variable {n m : Type*}

/-- A state sequence `u : ℕ → n → ℝ` satisfies the nonlinear recurrence `u (k + 1) = f (u k)` for
all `k < K`. -/
def IsNonlinearOrbitUpTo (f : (n → ℝ) → (n → ℝ)) (K : ℕ) (u : ℕ → n → ℝ) : Prop :=
  ∀ k < K, u (k + 1) = f (u k)

theorem isNonlinearOrbitUpTo_def (f : (n → ℝ) → (n → ℝ)) (K : ℕ) (u : ℕ → n → ℝ) :
    IsNonlinearOrbitUpTo f K u = (∀ k < K, u (k + 1) = f (u k)) := rfl

@[simp, grind =]
lemma isNonlinearOrbitUpTo_iff {f : (n → ℝ) → (n → ℝ)} {K : ℕ} {u : ℕ → n → ℝ} :
    IsNonlinearOrbitUpTo f K u ↔ ∀ k < K, u (k + 1) = f (u k) := Iff.rfl

/-- Iterated application `k ↦ f^[k] u₀` satisfies `IsNonlinearOrbitUpTo f K` for every `K`. -/
theorem isNonlinearOrbitUpTo_iterate (f : (n → ℝ) → (n → ℝ)) (K : ℕ) (u₀ : n → ℝ) :
    IsNonlinearOrbitUpTo f K (fun k ↦ f^[k] u₀) :=
  fun k _ ↦ Function.iterate_succ_apply' f k u₀

/-- Every finite-horizon nonlinear orbit satisfies `u k = f^[k] (u 0)` for all `k ≤ K`. -/
theorem IsNonlinearOrbitUpTo.eq_iterate {f : (n → ℝ) → (n → ℝ)} {K : ℕ} {u : ℕ → n → ℝ}
    (hu : IsNonlinearOrbitUpTo f K u) {k : ℕ} (hk : k ≤ K) :
    u k = f^[k] (u 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hu k (Nat.lt_of_succ_le hk), ih (Nat.le_of_succ_le hk), Function.iterate_succ_apply']

/-- Two trajectories `u, uHat : ℕ → n → ℝ` are `ε`-indistinguishable under a nonlinear
observation map `h : (n → ℝ) → (m → ℝ)` over `[0, K]` if
`∑ k ∈ Finset.range (K + 1), ‖toLp 2 (h (uHat k) - h (u k))‖ ^ 2 ≤ ε ^ 2`. -/
def AreNonlinearEpsIndistinguishable [Fintype m] (h : (n → ℝ) → (m → ℝ)) (K : ℕ) (ε : ℝ)
    (u uHat : ℕ → n → ℝ) : Prop :=
  ∑ k ∈ Finset.range (K + 1), ‖toLp 2 (h (uHat k) - h (u k))‖ ^ 2 ≤ ε ^ 2

theorem areNonlinearEpsIndistinguishable_def [Fintype m] (h : (n → ℝ) → (m → ℝ)) (K : ℕ)
    (ε : ℝ) (u uHat : ℕ → n → ℝ) :
    AreNonlinearEpsIndistinguishable h K ε u uHat =
      (∑ k ∈ Finset.range (K + 1), ‖toLp 2 (h (uHat k) - h (u k))‖ ^ 2 ≤ ε ^ 2) := rfl

@[simp, grind =]
lemma areNonlinearEpsIndistinguishable_iff [Fintype m] {h : (n → ℝ) → (m → ℝ)} {K : ℕ} {ε : ℝ}
    {u uHat : ℕ → n → ℝ} :
    AreNonlinearEpsIndistinguishable h K ε u uHat ↔
      ∑ k ∈ Finset.range (K + 1), ‖toLp 2 (h (uHat k) - h (u k))‖ ^ 2 ≤ ε ^ 2 := Iff.rfl

/-- Symmetry of `AreNonlinearEpsIndistinguishable` in `(u, uHat)`. -/
theorem AreNonlinearEpsIndistinguishable.symm [Fintype m] {h : (n → ℝ) → (m → ℝ)} {K : ℕ}
    {ε : ℝ} {u uHat : ℕ → n → ℝ} (hInd : AreNonlinearEpsIndistinguishable h K ε u uHat) :
    AreNonlinearEpsIndistinguishable h K ε uHat u := by
  rw [areNonlinearEpsIndistinguishable_iff] at hInd ⊢
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) hInd
  rw [← neg_sub (h (uHat k)) (h (u k)), toLp_neg, norm_neg]

/-- Reflexivity of `AreNonlinearEpsIndistinguishable` for every `ε : ℝ`. -/
theorem areNonlinearEpsIndistinguishable_refl [Fintype m] (h : (n → ℝ) → (m → ℝ)) (K : ℕ)
    (ε : ℝ) (u : ℕ → n → ℝ) :
    AreNonlinearEpsIndistinguishable h K ε u u := by
  rw [areNonlinearEpsIndistinguishable_iff]; simp [sq_nonneg ε]

end NonlinearOrbits

/-! ### 2. Empirical Observability Gramian and Linear Recovery -/

section EmpiricalGramian

variable {n m : Type*}

/-- Perturbed nonlinear trajectory `k ↦ f^[k] (u₀ + step • e_i)` starting from initial state
`u₀` perturbed along coordinate `i` by `step`. -/
def perturbedOrbit [DecidableEq n] (f : (n → ℝ) → (n → ℝ)) (u₀ : n → ℝ) (step : ℝ) (i : n)
    (k : ℕ) : n → ℝ :=
  f^[k] (u₀ + step • Pi.single i 1)

theorem perturbedOrbit_def [DecidableEq n] (f : (n → ℝ) → (n → ℝ)) (u₀ : n → ℝ) (step : ℝ)
    (i : n) (k : ℕ) :
    perturbedOrbit f u₀ step i k = f^[k] (u₀ + step • Pi.single i 1) := rfl

@[simp, grind =]
theorem perturbedOrbit_zero_step [DecidableEq n] (f : (n → ℝ) → (n → ℝ)) (u₀ : n → ℝ) (i : n)
    (k : ℕ) :
    perturbedOrbit f u₀ 0 i k = f^[k] u₀ := by
  simp [perturbedOrbit_def]

/-- Finite-difference output sensitivity matrix `Dy(k) : Matrix m I ℝ` at time step `k`, with
columns `D_i y(k) = (h (uHat_i(k)) - h (u(k))) / step` for `i ∈ I`. -/
noncomputable def empiricalOutputSensitivity [DecidableEq n] (f : (n → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (u₀ : n → ℝ) (step : ℝ) (I : Finset n) (k : ℕ) :
    Matrix m I ℝ :=
  Matrix.of fun r idx ↦ (h (perturbedOrbit f u₀ step idx.1 k) r - h (f^[k] u₀) r) / step

theorem empiricalOutputSensitivity_def [DecidableEq n] (f : (n → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (u₀ : n → ℝ) (step : ℝ) (I : Finset n) (k : ℕ) :
    empiricalOutputSensitivity f h u₀ step I k =
      Matrix.of fun r idx ↦ (h (perturbedOrbit f u₀ step idx.1 k) r - h (f^[k] u₀) r) / step := rfl

@[simp, grind =]
theorem empiricalOutputSensitivity_apply [DecidableEq n] (f : (n → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (u₀ : n → ℝ) (step : ℝ) (I : Finset n) (k : ℕ) (r : m) (idx : I) :
    empiricalOutputSensitivity f h u₀ step I k r idx =
      (h (perturbedOrbit f u₀ step idx.1 k) r - h (f^[k] u₀) r) / step := rfl

/-- Empirical observability Gramian `G = ∑_{k=0}^K (Dy(k))ᵀ Dy(k) : Matrix I I ℝ` on the active
coordinate index set `I : Finset n`. -/
noncomputable def empiricalObsGramian [DecidableEq n] [Fintype m] (f : (n → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (u₀ : n → ℝ) (step : ℝ) (K : ℕ) (I : Finset n) :
    Matrix I I ℝ :=
  ∑ k ∈ Finset.range (K + 1),
    (empiricalOutputSensitivity f h u₀ step I k)ᵀ * empiricalOutputSensitivity f h u₀ step I k

theorem empiricalObsGramian_def [DecidableEq n] [Fintype m] (f : (n → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (u₀ : n → ℝ) (step : ℝ) (K : ℕ) (I : Finset n) :
    empiricalObsGramian f h u₀ step K I =
      ∑ k ∈ Finset.range (K + 1),
        (empiricalOutputSensitivity f h u₀ step I k)ᵀ *
          empiricalOutputSensitivity f h u₀ step I k := rfl

/-- Transposing `empiricalObsGramian` leaves it unchanged. -/
@[simp]
theorem transpose_empiricalObsGramian [DecidableEq n] [Fintype m] (f : (n → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (u₀ : n → ℝ) (step : ℝ) (K : ℕ) (I : Finset n) :
    (empiricalObsGramian f h u₀ step K I)ᵀ = empiricalObsGramian f h u₀ step K I := by
  simp [empiricalObsGramian_def, Matrix.transpose_sum, Matrix.transpose_mul]

/-- Symmetry of `empiricalObsGramian`. -/
theorem isSymm_empiricalObsGramian [DecidableEq n] [Fintype m] (f : (n → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (u₀ : n → ℝ) (step : ℝ) (K : ℕ) (I : Finset n) :
    (empiricalObsGramian f h u₀ step K I).IsSymm :=
  transpose_empiricalObsGramian f h u₀ step K I

/-- Positive semidefiniteness of `empiricalObsGramian` over `ℝ` for every index subset `I`. -/
theorem posSemidef_empiricalObsGramian [DecidableEq n] [Fintype m] (f : (n → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (u₀ : n → ℝ) (step : ℝ) (K : ℕ) (I : Finset n) :
    (empiricalObsGramian f h u₀ step K I).PosSemidef := by
  rw [empiricalObsGramian_def]
  refine Matrix.posSemidef_sum (Finset.range (K + 1)) fun k _ ↦ ?_
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (empiricalOutputSensitivity f h u₀ step I k)

/-- Quadratic-form identity `v ⬝ᵥ (G_emp v) = ∑_{k=0}^K (Dy(k) v) ⬝ᵥ (Dy(k) v)` for
`empiricalObsGramian`. -/
theorem dotProduct_empiricalObsGramian_mulVec [DecidableEq n] [Fintype m]
    (f : (n → ℝ) → (n → ℝ)) (h : (n → ℝ) → (m → ℝ)) (u₀ : n → ℝ) (step : ℝ) (K : ℕ)
    (I : Finset n) (v : I → ℝ) :
    v ⬝ᵥ (empiricalObsGramian f h u₀ step K I *ᵥ v) =
      ∑ k ∈ Finset.range (K + 1),
        (empiricalOutputSensitivity f h u₀ step I k *ᵥ v) ⬝ᵥ
          (empiricalOutputSensitivity f h u₀ step I k *ᵥ v) := by
  rw [empiricalObsGramian_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec]

/-- Finite-difference readout gradient row vector `W(K) : Matrix (Fin 1) I ℝ` with entries
`D_i w = (w (uHat_i(K)) - w (u(K))) / step` for `i ∈ I`. -/
noncomputable def empiricalReadoutRow [DecidableEq n] (f : (n → ℝ) → (n → ℝ))
    (w : (n → ℝ) → ℝ) (u₀ : n → ℝ) (step : ℝ) (K : ℕ) (I : Finset n) : Matrix (Fin 1) I ℝ :=
  Matrix.of fun _ idx ↦ (w (perturbedOrbit f u₀ step idx.1 K) - w (f^[K] u₀)) / step

theorem empiricalReadoutRow_def [DecidableEq n] (f : (n → ℝ) → (n → ℝ)) (w : (n → ℝ) → ℝ)
    (u₀ : n → ℝ) (step : ℝ) (K : ℕ) (I : Finset n) :
    empiricalReadoutRow f w u₀ step K I =
      Matrix.of fun _ idx ↦ (w (perturbedOrbit f u₀ step idx.1 K) - w (f^[K] u₀)) / step := rfl

@[simp, grind =]
theorem empiricalReadoutRow_apply [DecidableEq n] (f : (n → ℝ) → (n → ℝ)) (w : (n → ℝ) → ℝ)
    (u₀ : n → ℝ) (step : ℝ) (K : ℕ) (I : Finset n) (r : Fin 1) (idx : I) :
    empiricalReadoutRow f w u₀ step K I r idx =
      (w (perturbedOrbit f u₀ step idx.1 K) - w (f^[K] u₀)) / step := rfl

private lemma iterate_mulVec_eq_pow [DecidableEq n] [Fintype n] (A : Matrix n n ℝ) (k : ℕ)
    (x : n → ℝ) :
    (fun v ↦ A *ᵥ v)^[k] x = (A ^ k) *ᵥ x := by
  induction k with
  | zero => simp [Matrix.one_mulVec]
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', mulVec_mulVec]

/-- Exact linear-system recovery: when `f(x) = A x`, `h(x) = H x`, `w(x) = (W x)_0`, `step ≠ 0`,
and `I = Finset.univ`, `empiricalObsGramian` coincides entrywise with `windowObsGramian A H K`
and `empiricalReadoutRow` coincides entrywise with `W * A ^ K`. -/
theorem empiricalObsGramian_linear_univ_eq [DecidableEq n] [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (H : Matrix m n ℝ) (W : Matrix (Fin 1) n ℝ)
    (u₀ : n → ℝ) {step : ℝ} (hstep : step ≠ 0) (K : ℕ) :
    (∀ i j : n,
      empiricalObsGramian (fun x ↦ A *ᵥ x) (fun x ↦ H *ᵥ x) u₀ step K Finset.univ
          ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩ =
        windowObsGramian A H K i j) ∧
    (∀ i : n,
      empiricalReadoutRow (fun x ↦ A *ᵥ x) (fun x ↦ (W *ᵥ x) 0) u₀ step K Finset.univ
          0 ⟨i, Finset.mem_univ i⟩ =
        (W * A ^ K) 0 i) := by
  have hsens : ∀ (k : ℕ) (r : m) (i : n),
      empiricalOutputSensitivity (fun x ↦ A *ᵥ x) (fun x ↦ H *ᵥ x) u₀ step Finset.univ k
        r ⟨i, Finset.mem_univ i⟩ = (H * A ^ k) r i := fun k r i ↦ by
    rw [empiricalOutputSensitivity_apply, perturbedOrbit_def, iterate_mulVec_eq_pow,
      iterate_mulVec_eq_pow, mulVec_add, mulVec_smul, mulVec_add, mulVec_smul,
      Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul,
      mul_div_cancel_left₀ _ hstep, mulVec_single_one]
    rfl
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [empiricalObsGramian_def, windowObsGramian_def, observabilityGramian_def,
      Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hsens k r i, hsens k r j]; rfl
  · rw [empiricalReadoutRow_apply, perturbedOrbit_def, iterate_mulVec_eq_pow,
      iterate_mulVec_eq_pow, mulVec_add, mulVec_smul, mulVec_add, mulVec_smul,
      Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul,
      mul_div_cancel_left₀ _ hstep, mulVec_single_one]
    rfl

/-- Primary QCQP empirical observability radius `ρ` on the active index subset `I : Finset n`. -/
noncomputable def empiricalObsRadius [DecidableEq n] [Fintype m] (f : (n → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (w : (n → ℝ) → ℝ) (u₀ : n → ℝ) (step : ℝ) (K : ℕ)
    (ε δ : ℝ) (I : Finset n) : ℝ :=
  primaryQcqpRadius ε δ (empiricalReadoutRow f w u₀ step K I)
    (empiricalObsGramian f h u₀ step K I) (posSemidef_empiricalObsGramian f h u₀ step K I)

theorem empiricalObsRadius_def [DecidableEq n] [Fintype m] (f : (n → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (w : (n → ℝ) → ℝ) (u₀ : n → ℝ) (step : ℝ) (K : ℕ)
    (ε δ : ℝ) (I : Finset n) :
    empiricalObsRadius f h w u₀ step K ε δ I =
      primaryQcqpRadius ε δ (empiricalReadoutRow f w u₀ step K I)
        (empiricalObsGramian f h u₀ step K I)
        (posSemidef_empiricalObsGramian f h u₀ step K I) := rfl

/-- Nonnegativity of `empiricalObsRadius`. -/
theorem empiricalObsRadius_nonneg [DecidableEq n] [Fintype m] (f : (n → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (w : (n → ℝ) → ℝ) (u₀ : n → ℝ) (step : ℝ) (K : ℕ)
    (ε δ : ℝ) (I : Finset n) :
    0 ≤ empiricalObsRadius f h w u₀ step K ε δ I :=
  primaryQcqpRadius_nonneg _ _ _ _ _

/-- Spectral closed form for `(empiricalObsRadius ...)^2` in any orthonormal eigenbasis `(T, σ)` of
`empiricalObsGramian f h u₀ step K I`. -/
theorem sq_empiricalObsRadius_eq_sum [DecidableEq n] [Fintype m] (f : (n → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (w : (n → ℝ) → ℝ) (u₀ : n → ℝ) (step : ℝ) (K : ℕ)
    {ε δ : ℝ} (I : Finset n) {σ : I → ℝ} {T : Matrix I I ℝ}
    (hT : IsOrthonormalEigenbasis (empiricalObsGramian f h u₀ step K I) σ T)
    (hε : 0 < ε) (hδ : 0 < δ) :
    (empiricalObsRadius f h w u₀ step K ε δ I) ^ 2 =
      ∑ idx : I, (((empiricalReadoutRow f w u₀ step K I) * T) 0 idx) ^ 2 *
        clampedInvWeight ε δ (σ idx) :=
  sq_primaryQcqpRadius_eq_sum (empiricalReadoutRow f w u₀ step K I)
    (posSemidef_empiricalObsGramian f h u₀ step K I) hT hε hδ

/-- Empirical predictability radius `ρ` at future lead time `K + ΔK` given observations over
`[0, K]` (Section 5). -/
noncomputable def empiricalPredictabilityRadius [DecidableEq n] [Fintype m]
    (f : (n → ℝ) → (n → ℝ)) (h : (n → ℝ) → (m → ℝ)) (w : (n → ℝ) → ℝ)
    (u₀ : n → ℝ) (step : ℝ) (K ΔK : ℕ) (ε δ : ℝ) (I : Finset n) : ℝ :=
  primaryQcqpRadius ε δ (empiricalReadoutRow f w u₀ step (K + ΔK) I)
    (empiricalObsGramian f h u₀ step K I) (posSemidef_empiricalObsGramian f h u₀ step K I)

theorem empiricalPredictabilityRadius_def [DecidableEq n] [Fintype m]
    (f : (n → ℝ) → (n → ℝ)) (h : (n → ℝ) → (m → ℝ)) (w : (n → ℝ) → ℝ)
    (u₀ : n → ℝ) (step : ℝ) (K ΔK : ℕ) (ε δ : ℝ) (I : Finset n) :
    empiricalPredictabilityRadius f h w u₀ step K ΔK ε δ I =
      primaryQcqpRadius ε δ (empiricalReadoutRow f w u₀ step (K + ΔK) I)
        (empiricalObsGramian f h u₀ step K I)
        (posSemidef_empiricalObsGramian f h u₀ step K I) := rfl

@[simp, grind =]
lemma empiricalPredictabilityRadius_zero [DecidableEq n] [Fintype m]
    (f : (n → ℝ) → (n → ℝ)) (h : (n → ℝ) → (m → ℝ)) (w : (n → ℝ) → ℝ)
    (u₀ : n → ℝ) (step : ℝ) (K : ℕ) (ε δ : ℝ) (I : Finset n) :
    empiricalPredictabilityRadius f h w u₀ step K 0 ε δ I =
      empiricalObsRadius f h w u₀ step K ε δ I := by
  simp [empiricalPredictabilityRadius_def, empiricalObsRadius_def]

end EmpiricalGramian

/-! ### 3. Index Enlargement, Decoupling Invariance, and Effective Regions -/

section EffectiveSubspace

variable {n m : Type*}

/-- Principal-submatrix property of `empiricalObsGramian`: for `I ⊆ J`, the `(i, j)` entry of
`empiricalObsGramian` on `I` agrees identically with the `(i, j)` entry on `J`. -/
theorem empiricalObsGramian_submatrix_of_subset [DecidableEq n] [Fintype m]
    (f : (n → ℝ) → (n → ℝ)) (h : (n → ℝ) → (m → ℝ)) (u₀ : n → ℝ) (step : ℝ) (K : ℕ)
    {I J : Finset n} (hIJ : I ⊆ J) (i j : I) :
    empiricalObsGramian f h u₀ step K I i j =
      empiricalObsGramian f h u₀ step K J ⟨i.1, hIJ i.2⟩ ⟨j.1, hIJ j.2⟩ := by
  rw [empiricalObsGramian_def, empiricalObsGramian_def, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rfl

/-- Column-submatrix property of `empiricalReadoutRow` for `I ⊆ J`. -/
theorem empiricalReadoutRow_submatrix_of_subset [DecidableEq n] (f : (n → ℝ) → (n → ℝ))
    (w : (n → ℝ) → ℝ) (u₀ : n → ℝ) (step : ℝ) (K : ℕ) {I J : Finset n}
    (hIJ : I ⊆ J) (i : I) :
    empiricalReadoutRow f w u₀ step K I 0 i =
      empiricalReadoutRow f w u₀ step K J 0 ⟨i.1, hIJ i.2⟩ := rfl

private lemma sum_subtype_sub_eq {I J : Finset n} (hIJ : I ⊆ J) (g : J → ℝ)
    (hzero : ∀ c : J, c.1 ∉ I → g c = 0) :
    (∑ c : J, g c) = ∑ c : I, g ⟨c.1, hIJ c.2⟩ := by
  classical
  have hfilt : (∑ c : J, g c) = ∑ c ∈ Finset.univ.filter (fun c : J ↦ c.1 ∈ I), g c := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact hzero c hc
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun (c : I) _ ↦ (⟨c.1, hIJ c.2⟩ : J))
    (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext (congrArg (Subtype.val : J → n) heq))
    (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
  have hcI : c.1 ∈ I := (Finset.mem_filter.mp hc).2
  exact ⟨⟨c.1, hcI⟩, Finset.mem_univ _, Subtype.ext rfl⟩

private noncomputable def extendOrthoToSuperset [DecidableEq n] {I J : Finset n}
    (T_I : Matrix I I ℝ) : Matrix J J ℝ :=
  Matrix.of fun a b ↦
    if ha : a.1 ∈ I then
      if hb : b.1 ∈ I then T_I ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
    else
      if a = b then 1 else 0

private lemma extendOrthoToSuperset_apply_mem_mem [DecidableEq n] {I J : Finset n}
    (T_I : Matrix I I ℝ) {a b : J} (ha : a.1 ∈ I) (hb : b.1 ∈ I) :
    extendOrthoToSuperset T_I a b = T_I ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
  simp [extendOrthoToSuperset, Matrix.of_apply, ha, hb]

private lemma extendOrthoToSuperset_apply_mem_not_mem [DecidableEq n] {I J : Finset n}
    (T_I : Matrix I I ℝ) {a b : J} (ha : a.1 ∈ I) (hb : b.1 ∉ I) :
    extendOrthoToSuperset T_I a b = 0 := by
  simp [extendOrthoToSuperset, Matrix.of_apply, ha, hb]

private lemma extendOrthoToSuperset_apply_not_mem [DecidableEq n] {I J : Finset n}
    (T_I : Matrix I I ℝ) {a b : J} (ha : a.1 ∉ I) :
    extendOrthoToSuperset T_I a b = if a = b then 1 else 0 := by
  simp [extendOrthoToSuperset, Matrix.of_apply, ha]

private lemma extendOrthoToSuperset_mem_orthogonalGroup [DecidableEq n] {I J : Finset n}
    (hIJ : I ⊆ J) {T_I : Matrix I I ℝ} (hT : T_I ∈ Matrix.orthogonalGroup I ℝ) :
    extendOrthoToSuperset T_I ∈ Matrix.orthogonalGroup J ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hT ⊢
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases ha : a.1 ∈ I <;> by_cases hb : b.1 ∈ I
  · have hsum : (∑ c : J, extendOrthoToSuperset T_I a c *
        (extendOrthoToSuperset T_I)ᵀ c b) =
        ∑ c : I, T_I ⟨a.1, ha⟩ c * T_Iᵀ c ⟨b.1, hb⟩ := by
      rw [sum_subtype_sub_eq hIJ _ fun c hc ↦ by
        rw [extendOrthoToSuperset_apply_mem_not_mem T_I ha hc, zero_mul]]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Matrix.transpose_apply, extendOrthoToSuperset_apply_mem_mem T_I ha c.2,
        extendOrthoToSuperset_apply_mem_mem T_I hb c.2, Matrix.transpose_apply]
    rw [hsum, ← Matrix.mul_apply, hT, Matrix.one_apply]
    have heq : (⟨a.1, ha⟩ = (⟨b.1, hb⟩ : I)) ↔ (a = b) :=
      ⟨fun h ↦ Subtype.ext (congrArg (Subtype.val : I → n) h),
       fun h ↦ Subtype.ext (congrArg (Subtype.val : J → n) h)⟩
    simp [heq]
  · have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
    simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc : c.1 ∈ I
    · rw [Matrix.transpose_apply, extendOrthoToSuperset_apply_not_mem T_I hb,
        ite_eq_right_iff.mpr (fun (h : b = c) ↦ False.elim (hb (h ▸ hc))), mul_zero]
    · rw [extendOrthoToSuperset_apply_mem_not_mem T_I ha hc, zero_mul]
  · have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
    simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc : c.1 ∈ I
    · rw [extendOrthoToSuperset_apply_not_mem T_I ha,
        ite_eq_right_iff.mpr (fun (h : a = c) ↦ False.elim (ha (h ▸ hc))), zero_mul]
    · rw [Matrix.transpose_apply, extendOrthoToSuperset_apply_mem_not_mem T_I hb hc, mul_zero]
  · rw [Finset.sum_eq_single a]
    · rw [Matrix.transpose_apply, extendOrthoToSuperset_apply_not_mem T_I ha,
        extendOrthoToSuperset_apply_not_mem T_I hb]
      simp only [↓reduceIte, one_mul, eq_comm]
    · intro c _ hca
      rw [extendOrthoToSuperset_apply_not_mem T_I ha,
        ite_eq_right_iff.mpr (fun (h : a = c) ↦ False.elim (hca h.symm)), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem

/-- Exact invariance of `empiricalObsRadius` under enlargement `I ⊆ J` when every coordinate
`j ∈ J \ I` has zero finite-difference sensitivity on observations over `[0, K]` and on the
target readout at step `K`. -/
theorem empiricalObsRadius_eq_of_decoupled [DecidableEq n] [Fintype m]
    (f : (n → ℝ) → (n → ℝ)) (h : (n → ℝ) → (m → ℝ)) (w : (n → ℝ) → ℝ)
    (u₀ : n → ℝ) (step : ℝ) (K : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {I J : Finset n} (hIJ : I ⊆ J)
    (hdec : ∀ j ∈ J, j ∉ I →
      (∀ k ≤ K, ∀ r : m, h (perturbedOrbit f u₀ step j k) r = h (f^[k] u₀) r) ∧
      w (perturbedOrbit f u₀ step j K) = w (f^[K] u₀)) :
    empiricalObsRadius f h w u₀ step K ε δ J = empiricalObsRadius f h w u₀ step K ε δ I := by
  let G_I := empiricalObsGramian f h u₀ step K I
  let G_J := empiricalObsGramian f h u₀ step K J
  let M_I := empiricalReadoutRow f w u₀ step K I
  let M_J := empiricalReadoutRow f w u₀ step K J
  have hGI_psd := posSemidef_empiricalObsGramian f h u₀ step K I
  have hGJ_psd := posSemidef_empiricalObsGramian f h u₀ step K J
  let σ_I : I → ℝ := hGI_psd.isHermitian.eigenvalues
  let T_I : Matrix I I ℝ := hGI_psd.isHermitian.eigenvectorUnitary
  have hOrth_I : IsOrthonormalEigenbasis G_I σ_I T_I :=
    isOrthonormalEigenbasis_eigenvectorUnitary hGI_psd.isHermitian
  let σ_J : J → ℝ := fun a ↦ if ha : a.1 ∈ I then σ_I ⟨a.1, ha⟩ else 0
  let T_J : Matrix J J ℝ := extendOrthoToSuperset T_I
  have hGJ_zero : ∀ a b : J, (a.1 ∉ I ∨ b.1 ∉ I) → G_J a b = 0 := fun a b hor ↦ by
    dsimp [G_J]; rw [empiricalObsGramian_def, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Matrix.transpose_apply, empiricalOutputSensitivity_apply, empiricalOutputSensitivity_apply]
    have hkK : k ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rcases hor with ha | hb
    · rw [(hdec a.1 a.2 ha).1 k hkK r]; simp
    · rw [(hdec b.1 b.2 hb).1 k hkK r]; simp
  have hMJ_zero : ∀ a : J, a.1 ∉ I → M_J 0 a = 0 := fun a ha ↦ by
    dsimp [M_J]; rw [(hdec a.1 a.2 ha).2]; simp
  have hOrth_J : IsOrthonormalEigenbasis G_J σ_J T_J := by
    refine ⟨extendOrthoToSuperset_mem_orthogonalGroup hIJ hOrth_I.1, ?_⟩
    ext a b
    rw [Matrix.mul_apply, mul_diagonal]
    by_cases ha : a.1 ∈ I <;> by_cases hb : b.1 ∈ I
    · have hsum : (∑ c : J, G_J a c * T_J c b) = ∑ c : I, G_I ⟨a.1, ha⟩ c * T_I c ⟨b.1, hb⟩ := by
        rw [sum_subtype_sub_eq hIJ _ fun c hc ↦ by
          rw [hGJ_zero a c (Or.inr hc), zero_mul]]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hG_eq : G_J a ⟨c.1, hIJ c.2⟩ = G_I ⟨a.1, ha⟩ c :=
          (empiricalObsGramian_submatrix_of_subset f h u₀ step K hIJ ⟨a.1, ha⟩ c).symm
        dsimp [T_J]
        rw [hG_eq, extendOrthoToSuperset_apply_mem_mem T_I (a := ⟨c.1, hIJ c.2⟩) (b := b) c.2 hb]
      rw [hsum, ← Matrix.mul_apply, hOrth_I.2, mul_diagonal]
      dsimp [T_J, σ_J]
      rw [extendOrthoToSuperset_apply_mem_mem T_I ha hb]
      simp only [hb, ↓reduceDIte]
    · have hlhs : (∑ c : J, G_J a c * T_J c b) = 0 := Finset.sum_eq_zero fun c _ ↦ by
        by_cases hc : c.1 ∈ I
        · dsimp [T_J]; rw [extendOrthoToSuperset_apply_mem_not_mem T_I hc hb, mul_zero]
        · rw [hGJ_zero a c (Or.inr hc), zero_mul]
      rw [hlhs]
      dsimp [T_J]
      rw [extendOrthoToSuperset_apply_mem_not_mem T_I ha hb, zero_mul]
    · have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
      have hlhs : (∑ c : J, G_J a c * T_J c b) = 0 := Finset.sum_eq_zero fun c _ ↦ by
        rw [hGJ_zero a c (Or.inl ha), zero_mul]
      rw [hlhs]
      dsimp [T_J]
      rw [extendOrthoToSuperset_apply_not_mem T_I ha,
        ite_eq_right_iff.mpr (fun (h : a = b) ↦ False.elim (hab h)), zero_mul]
    · have hlhs : (∑ c : J, G_J a c * T_J c b) = 0 := Finset.sum_eq_zero fun c _ ↦ by
        rw [hGJ_zero a c (Or.inl ha), zero_mul]
      rw [hlhs]
      dsimp [σ_J]
      simp only [hb, ↓reduceDIte, mul_zero]
  have hMT_J : ∀ b : J, (M_J * T_J) 0 b =
      if hb : b.1 ∈ I then (M_I * T_I) 0 ⟨b.1, hb⟩ else 0 := fun b ↦ by
    rw [Matrix.mul_apply]
    by_cases hb : b.1 ∈ I
    · simp only [hb, ↓reduceDIte, Matrix.mul_apply]
      rw [sum_subtype_sub_eq hIJ _ fun c hc ↦ by
        rw [hMJ_zero c hc, zero_mul]]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp [M_I, M_J, T_J]
      rw [extendOrthoToSuperset_apply_mem_mem T_I (a := ⟨c.1, hIJ c.2⟩) (b := b) c.2 hb]
    · simp only [hb, ↓reduceDIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc : c.1 ∈ I
      · dsimp [T_J]; rw [extendOrthoToSuperset_apply_mem_not_mem T_I hc hb, mul_zero]
      · rw [hMJ_zero c hc, zero_mul]
  have hsq_eq : (empiricalObsRadius f h w u₀ step K ε δ J) ^ 2 =
      (empiricalObsRadius f h w u₀ step K ε δ I) ^ 2 := by
    rw [sq_empiricalObsRadius_eq_sum f h w u₀ step K J hOrth_J hε hδ,
      sq_empiricalObsRadius_eq_sum f h w u₀ step K I hOrth_I hε hδ]
    change ∑ b : J, (M_J * T_J) 0 b ^ 2 * clampedInvWeight ε δ (σ_J b) =
      ∑ b : I, (M_I * T_I) 0 b ^ 2 * clampedInvWeight ε δ (σ_I b)
    rw [sum_subtype_sub_eq hIJ _ fun b hb ↦ by
      rw [hMT_J b]; simp only [hb, ↓reduceDIte]; ring]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hMT_J ⟨b.1, hIJ b.2⟩]
    simp only [b.2, ↓reduceDIte, σ_J]
  have hnnJ := empiricalObsRadius_nonneg f h w u₀ step K ε δ J
  have hnnI := empiricalObsRadius_nonneg f h w u₀ step K ε δ I
  nlinarith

/-- Definition 2: an active coordinate subset `I : Finset n` is an
`ε, δ, τ`-effective subspace if enlarging `I` to any superset `J ⊇ I` changes `empiricalObsRadius`
by at most `τ`. -/
def IsEffectiveSubspace [DecidableEq n] [Fintype m] (f : (n → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (w : (n → ℝ) → ℝ) (u₀ : n → ℝ) (step : ℝ) (K : ℕ)
    (ε δ τ : ℝ) (I : Finset n) : Prop :=
  ∀ J : Finset n, I ⊆ J →
    |empiricalObsRadius f h w u₀ step K ε δ J - empiricalObsRadius f h w u₀ step K ε δ I| ≤ τ

theorem isEffectiveSubspace_def [DecidableEq n] [Fintype m] (f : (n → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (w : (n → ℝ) → ℝ) (u₀ : n → ℝ) (step : ℝ) (K : ℕ)
    (ε δ τ : ℝ) (I : Finset n) :
    IsEffectiveSubspace f h w u₀ step K ε δ τ I =
      (∀ J : Finset n, I ⊆ J →
        |empiricalObsRadius f h w u₀ step K ε δ J -
          empiricalObsRadius f h w u₀ step K ε δ I| ≤ τ) := rfl

@[simp, grind =]
lemma isEffectiveSubspace_iff [DecidableEq n] [Fintype m] {f : (n → ℝ) → (n → ℝ)}
    {h : (n → ℝ) → (m → ℝ)} {w : (n → ℝ) → ℝ} {u₀ : n → ℝ} {step : ℝ} {K : ℕ}
    {ε δ τ : ℝ} {I : Finset n} :
    IsEffectiveSubspace f h w u₀ step K ε δ τ I ↔
      ∀ J : Finset n, I ⊆ J →
        |empiricalObsRadius f h w u₀ step K ε δ J -
          empiricalObsRadius f h w u₀ step K ε δ I| ≤ τ := Iff.rfl

/-- Definition 2: a spatial grid region
`reg : Finset (Fin n₁ × Fin n₂)` is an effective region for a two-component Burgers discretization
if its associated state index set `burgersRegionIndices reg` is an effective subspace. -/
def IsEffectiveRegion {n₁ n₂ : ℕ} [Fintype m]
    (f : (BurgersGridIdx n₁ n₂ → ℝ) → (BurgersGridIdx n₁ n₂ → ℝ))
    (h : (BurgersGridIdx n₁ n₂ → ℝ) → (m → ℝ))
    (w : (BurgersGridIdx n₁ n₂ → ℝ) → ℝ)
    (u₀ : BurgersGridIdx n₁ n₂ → ℝ) (step : ℝ) (K : ℕ) (ε δ τ : ℝ)
    (reg : Finset (Fin n₁ × Fin n₂)) : Prop :=
  IsEffectiveSubspace f h w u₀ step K ε δ τ (burgersRegionIndices reg)

theorem isEffectiveRegion_def {n₁ n₂ : ℕ} [Fintype m]
    (f : (BurgersGridIdx n₁ n₂ → ℝ) → (BurgersGridIdx n₁ n₂ → ℝ))
    (h : (BurgersGridIdx n₁ n₂ → ℝ) → (m → ℝ))
    (w : (BurgersGridIdx n₁ n₂ → ℝ) → ℝ)
    (u₀ : BurgersGridIdx n₁ n₂ → ℝ) (step : ℝ) (K : ℕ) (ε δ τ : ℝ)
    (reg : Finset (Fin n₁ × Fin n₂)) :
    IsEffectiveRegion f h w u₀ step K ε δ τ reg =
      IsEffectiveSubspace f h w u₀ step K ε δ τ (burgersRegionIndices reg) := rfl

/-- Decoupled exterior dynamics imply `IsEffectiveSubspace` for every nonnegative tolerance
`τ ≥ 0` (including the benchmark threshold `τ = 10⁻⁴`). -/
theorem isEffectiveSubspace_of_decoupled [DecidableEq n] [Fintype m] (f : (n → ℝ) → (n → ℝ))
    (h : (n → ℝ) → (m → ℝ)) (w : (n → ℝ) → ℝ) (u₀ : n → ℝ) (step : ℝ) (K : ℕ)
    {ε δ τ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hτ : 0 ≤ τ) {I : Finset n}
    (hdec : ∀ j : n, j ∉ I →
      (∀ k ≤ K, ∀ r : m, h (perturbedOrbit f u₀ step j k) r = h (f^[k] u₀) r) ∧
      w (perturbedOrbit f u₀ step j K) = w (f^[K] u₀)) :
    IsEffectiveSubspace f h w u₀ step K ε δ τ I := by
  intro J hIJ
  rw [empiricalObsRadius_eq_of_decoupled f h w u₀ step K hε hδ hIJ
    (fun j _ hjI ↦ hdec j hjI), sub_self, abs_zero]
  exact hτ

/-- Filter-comparison criterion (Section 4.1): an estimator with error `err` outperforms the
worst-case indistinguishable variation `ρ` when `err < ρ`. -/
def OutperformsWorstIndistinguishable (err ρ : ℝ) : Prop := err < ρ

theorem outperformsWorstIndistinguishable_def (err ρ : ℝ) :
    OutperformsWorstIndistinguishable err ρ = (err < ρ) := rfl

@[simp, grind =]
lemma outperformsWorstIndistinguishable_iff {err ρ : ℝ} :
    OutperformsWorstIndistinguishable err ρ ↔ err < ρ := Iff.rfl

/-- Filter-inadequacy criterion (Section 4.1): an estimator with error `err` is inadequate when
`ρ < err`. -/
def IsInadequateEstimator (err ρ : ℝ) : Prop := ρ < err

theorem isInadequateEstimator_def (err ρ : ℝ) :
    IsInadequateEstimator err ρ = (ρ < err) := rfl

@[simp, grind =]
lemma isInadequateEstimator_iff {err ρ : ℝ} :
    IsInadequateEstimator err ρ ↔ ρ < err := Iff.rfl

/-- Under strong observability (`ρ < tol`), any estimator outperforming `ρ` achieves error strictly
below `tol`. -/
theorem lt_tol_of_outperforms_of_isStronglyObservable {err ρ tol : ℝ}
    (herr : OutperformsWorstIndistinguishable err ρ) (hobs : IsStronglyObservable ρ tol) :
    err < tol :=
  lt_trans herr hobs

end EffectiveSubspace

/-! ### 4. Nonlinear Empirical Gramian Coupling Witness (`Fin 2`) -/

section NonlinearWitness

/-- Concrete 2-state nonlinear discrete system `f(u₀, u₁) = (u₀ + u₁², u₁)`, `h(u) = u₀`,
`w(u) = u₀` evaluated along `u₀ = (0, 1)` over `K = 1` with step `step = 1 / 2`: the empirical
observability Gramian exhibits non-diagonal quadratic sensitivity `G_emp = [[2, 5/2], [5/2, 25/4]]`
capturing second-order nonlinear coupling absent at the origin. -/
theorem fin2_nonlinear_empiricalObsGramian_coupling_witness :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u ↦ ![u 0 + u 1 ^ 2, u 1]
    let h : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun u ↦ ![u 0]
    let u₀ : Fin 2 → ℝ := ![0, 1]
    let G := empiricalObsGramian f h u₀ (1 / 2) 1 Finset.univ
    G.PosSemidef ∧
    G ⟨0, Finset.mem_univ 0⟩ ⟨0, Finset.mem_univ 0⟩ = 2 ∧
    G ⟨0, Finset.mem_univ 0⟩ ⟨1, Finset.mem_univ 1⟩ = 5 / 2 ∧
    G ⟨1, Finset.mem_univ 1⟩ ⟨1, Finset.mem_univ 1⟩ = 25 / 4 := by
  intro f h u₀ G
  refine ⟨posSemidef_empiricalObsGramian f h u₀ (1 / 2) 1 Finset.univ, ?_, ?_, ?_⟩ <;>
  · dsimp only [G, empiricalObsGramian, empiricalOutputSensitivity, perturbedOrbit]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_one]
    simp [f, h, u₀, Matrix.vecHead, Matrix.vecTail]
    norm_num

end NonlinearWitness

end Papers.arxiv_2307_07178
