module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Anuradha M. Annaswamy,
   "Indirect Adaptive Optimal Control in the Presence of Input Saturation", arXiv:2303.06221,
   https://arxiv.org/abs/2303.06221. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2303_06221.PersistentExcitation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact

/-!
# Finite-Time Parameter Accuracy and Uniform Asymptotic Stability under Persistent Excitation

Formalization in Lean with standard axioms of Lemma 1 and Theorem 3 (Section IV.A.3) of Sunbochen
Tang and Anuradha M. Annaswamy, *Indirect Adaptive Optimal Control in the Presence of Input
Saturation*, `arXiv:2303.06221`:

1. **High-Order Tuner adaptive error system (`IsHOTPESystem`,
   `IsUniformlyAsymptoticallyStableOrigin`)**:
   - Coupled tracking-error and parameter-estimator error differential equations with support mask
     `mask`, positive block weights `w`, entrywise scaling `blockWeightMul`, and Lyapunov decay
     `\label{equ:Lyapunov}`.
2. **Coercivity, monotonicity, and finite-time Lyapunov contraction**:
   - `hotLyapunov_lower`, `hotLyapunov_upper`, `hotLyapunov_antitone`, and
     `exists_time_hotLyapunov_le`: under persistent excitation (`IsPersistentlyExciting`) of the
     augmented regressor `Φ_a` and full column rank of `B_p`, `blockHotLyapunov` decays below any
     `ρ > 0` within a uniform horizon `T > 0` (used in `HOTStability` for Lemma 1 and Theorem 3).

## Main declarations

- `Papers.arxiv_2303_06221.blockWeightMul`,
  `Papers.arxiv_2303_06221.IsHOTPESystem`,
  `Papers.arxiv_2303_06221.IsUniformlyAsymptoticallyStableOrigin`,
  `Papers.arxiv_2303_06221.hotLyapunov_lower`,
  `Papers.arxiv_2303_06221.hotLyapunov_upper`,
  `Papers.arxiv_2303_06221.hotLyapunov_antitone`,
  `Papers.arxiv_2303_06221.exists_time_hotLyapunov_le`.

## Source correspondence

Anchored to `main.tex` (lines 290–347 and 406–416):
- `\label{equ:HT_adap}`, `\label{equ:Lyapunov}`: `IsHOTPESystem`, `hotLyapunov_lower`,
  `hotLyapunov_upper`, `hotLyapunov_antitone`.
- `\label{lemma: theta_bound}`, `\label{thm: PE}`: `IsUniformlyAsymptoticallyStableOrigin`,
  `exists_time_hotLyapunov_le`.

## Formalization notes

- **Error coordinates (`Theorem 3`, `main.tex:411`)**: `IsHOTPESystem` and
  `IsUniformlyAsymptoticallyStableOrigin` use shifted error coordinates
  `(e_u, Ξ_a - Θ_a, Θ̃_a)` with origin `(0, 0, 0)` rather than the printed
  `e_u = 0, Ξ_a = 0, Θ_a = 0` (`Θ_a` is the constant unknown true parameter matrix).
- **Explicit regularity, rank, and horizon (`Lemma 1`, `main.tex:406–408`)**:
  `exists_time_hotLyapunov_le` explicitly assumes bounded `Φ'_a`, full column rank of `B_p`,
  inclusion of `Ξ_a - Θ_a` in `z(t₁)`, and the interval `[t₁, t₁ + T]`.
- **HOT normalization**: `IsHOTPESystem` incorporates the repaired
  Lyapunov dissipation threshold (`hμ` in `MSACStability.lean`).
-/

public section

open Filter MeasureTheory Matrix Set Topology
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2303_06221

/-! ### Part 4: Finite-Time Parameter Accuracy (Lemma 1) and Uniform Asymptotic Stability -/

/-- Entrywise weight multiplication `(w ⊙ A) i j = w i j * A i j`. -/
@[expose] def blockWeightMul {m n : ℕ} (w : Fin m → Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ w i j * A i j

/-- Entrywise evaluation of `blockWeightMul`. -/
@[simp]
theorem blockWeightMul_apply {m n : ℕ} (w : Fin m → Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    blockWeightMul w A i j = w i j * A i j := rfl

/-- Entrywise support-mask projection `(mask ⊙ A) i j = if mask i j then A i j else 0`. -/
@[expose] def blockMaskMul {m n : ℕ} (mask : Fin m → Fin n → Bool)
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if mask i j then A i j else 0

/-- Entrywise evaluation of `blockMaskMul`. -/
@[simp]
theorem blockMaskMul_apply {m n : ℕ} (mask : Fin m → Fin n → Bool)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    blockMaskMul mask A i j = if mask i j then A i j else 0 := rfl

/-- High-Order Tuner adaptive parameter-estimation error system (`\label{equ:HT_adap}` and
`\label{equ:Lyapunov}`) in shifted error coordinates `(e_u, Ξ_a, Θ_tilde)` on `[t₀, ∞)`,
with support mask `mask` and positive on-support block weights `w`. -/
structure IsHOTPESystem {n_x n_u p : ℕ}
    (A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ) (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (mask : Fin n_u → Fin p → Bool) (w : Fin n_u → Fin p → ℝ)
    (w_min γ β μ c_e c_θ t₀ : ℝ)
    (Φ_a : ℝ → EuclideanSpace ℝ (Fin p))
    (e_u : ℝ → EuclideanSpace ℝ (Fin n_x))
    (Ξ_a Θ_tilde : ℝ → Matrix (Fin n_u) (Fin p) ℝ) : Prop where
  P_symm : P.IsSymm
  P_posDef : P.PosDef
  Q_symm : Q.IsSymm
  Q_posDef : Q.PosDef
  lyap_eq : A_mᵀ * P + P * A_m = -Q
  w_min_pos : 0 < w_min
  w_ge : ∀ i j, mask i j = true → w_min ≤ w i j
  γ_pos : 0 < γ
  β_pos : 0 < β
  μ_nonneg : 0 ≤ μ
  c_e_pos : 0 < c_e
  c_θ_pos : 0 < c_θ
  mask_Ξ : ∀ t : ℝ, ∀ i j, mask i j = false → Ξ_a t i j = 0
  mask_Θ : ∀ t : ℝ, ∀ i j, mask i j = false → Θ_tilde t i j = 0
  hasDerivAt_e_u : ∀ t ≥ t₀,
    HasDerivAt e_u
      (A_m.toEuclideanLin (e_u t) +
        B_p.toEuclideanLin ((blockWeightMul w (Θ_tilde t)).toEuclideanLin (Φ_a t))) t
  hasDerivAt_Ξ_a : ∀ t ≥ t₀, ∀ i j, mask i j = true →
    HasDerivAt (fun s ↦ Ξ_a s i j)
      ((-γ) * ((B_pᵀ * P).toEuclideanLin (e_u t) i) * Φ_a t j) t
  hasDerivAt_Θ_tilde : ∀ t ≥ t₀, ∀ i j, mask i j = true →
    HasDerivAt (fun s ↦ Θ_tilde s i j)
      ((-β * (1 + μ * ‖Φ_a t‖ ^ 2)) * (Θ_tilde t i j - Ξ_a t i j)) t
  lyap_decay : ∀ t ≥ t₀, ∃ dV : ℝ,
    HasDerivAt (fun s ↦ blockHotLyapunov P w γ (e_u s) (Ξ_a s) (Θ_tilde s)) dV t ∧
      dV ≤ -c_e * ‖e_u t‖ ^ 2 - c_θ * frobNormSq (Θ_tilde t - Ξ_a t)

/-- **Uniform asymptotic stability of the High-Order Tuner adaptive error origin**: uniform
Lyapunov stability (`∀ ε > 0, ∃ η > 0, ...`) together with uniform attractivity
(`∃ r₀ > 0, ∀ δ > 0, ∃ T > 0, ...`) uniformly over all initial times `t₁ ≥ t₀` and all system
trajectories. -/
def IsUniformlyAsymptoticallyStableOrigin {n_x n_u p : ℕ}
    (A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ) (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (mask : Fin n_u → Fin p → Bool) (w : Fin n_u → Fin p → ℝ)
    (w_min γ β μ c_e c_θ t₀ : ℝ)
    (Φ_a : ℝ → EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ ε > 0, ∃ η > 0,
    ∀ (e_u : ℝ → EuclideanSpace ℝ (Fin n_x))
      (Ξ_a Θ_tilde : ℝ → Matrix (Fin n_u) (Fin p) ℝ),
      IsHOTPESystem A_m P Q B_p mask w w_min γ β μ c_e c_θ t₀ Φ_a e_u Ξ_a Θ_tilde →
      ∀ t₁ ≥ t₀, adaptiveErrorNormSq (e_u t₁) (Ξ_a t₁) (Θ_tilde t₁) < η ^ 2 →
      ∀ t ≥ t₁, adaptiveErrorNormSq (e_u t) (Ξ_a t) (Θ_tilde t) < ε ^ 2) ∧
  (∃ r₀ > 0, ∀ δ > 0, ∃ T > 0,
    ∀ (e_u : ℝ → EuclideanSpace ℝ (Fin n_x))
      (Ξ_a Θ_tilde : ℝ → Matrix (Fin n_u) (Fin p) ℝ),
      IsHOTPESystem A_m P Q B_p mask w w_min γ β μ c_e c_θ t₀ Φ_a e_u Ξ_a Θ_tilde →
      ∀ t₁ ≥ t₀, adaptiveErrorNormSq (e_u t₁) (Ξ_a t₁) (Θ_tilde t₁) < r₀ ^ 2 →
      ∀ t ≥ t₁ + T, adaptiveErrorNormSq (e_u t) (Ξ_a t) (Θ_tilde t) < δ ^ 2)

/-- Definitional unfolding of `IsUniformlyAsymptoticallyStableOrigin`. -/
theorem isUniformlyAsymptoticallyStableOrigin_def {n_x n_u p : ℕ}
    (A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ) (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (mask : Fin n_u → Fin p → Bool) (w : Fin n_u → Fin p → ℝ)
    (w_min γ β μ c_e c_θ t₀ : ℝ)
    (Φ_a : ℝ → EuclideanSpace ℝ (Fin p)) :
    IsUniformlyAsymptoticallyStableOrigin A_m P Q B_p mask w w_min γ β μ c_e c_θ t₀ Φ_a ↔
      (∀ ε > 0, ∃ η > 0, ∀ (e_u : ℝ → EuclideanSpace ℝ (Fin n_x))
        (Ξ_a Θ_tilde : ℝ → Matrix (Fin n_u) (Fin p) ℝ),
        IsHOTPESystem A_m P Q B_p mask w w_min γ β μ c_e c_θ t₀ Φ_a e_u Ξ_a Θ_tilde →
        ∀ t₁ ≥ t₀, adaptiveErrorNormSq (e_u t₁) (Ξ_a t₁) (Θ_tilde t₁) < η ^ 2 →
        ∀ t ≥ t₁, adaptiveErrorNormSq (e_u t) (Ξ_a t) (Θ_tilde t) < ε ^ 2) ∧
      (∃ r₀ > 0, ∀ δ > 0, ∃ T > 0, ∀ (e_u : ℝ → EuclideanSpace ℝ (Fin n_x))
        (Ξ_a Θ_tilde : ℝ → Matrix (Fin n_u) (Fin p) ℝ),
        IsHOTPESystem A_m P Q B_p mask w w_min γ β μ c_e c_θ t₀ Φ_a e_u Ξ_a Θ_tilde →
        ∀ t₁ ≥ t₀, adaptiveErrorNormSq (e_u t₁) (Ξ_a t₁) (Θ_tilde t₁) < r₀ ^ 2 →
        ∀ t ≥ t₁ + T, adaptiveErrorNormSq (e_u t) (Ξ_a t) (Θ_tilde t) < δ ^ 2) := Iff.rfl

private lemma frobNormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma frobNormSq_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq (A + B) ≤ 2 * (frobNormSq A + frobNormSq B) := by
  simp only [frobNormSq_def, Matrix.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
    nlinarith [sq_nonneg (A i j - B i j)]

private lemma frobNormSq_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq (A - B) ≤ 2 * (frobNormSq A + frobNormSq B) := by
  simp only [frobNormSq_def, Matrix.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
    nlinarith [sq_nonneg (A i j + B i j)]

private lemma frobNormSq_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
  simp only [frobNormSq_def, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

private lemma two_abs_frobInner_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    |2 * frobInner A B| ≤ frobNormSq A + frobNormSq B := by
  have h1 := frobNormSq_nonneg (A + B); have h2 := frobNormSq_nonneg (A - B)
  simp only [frobNormSq_def, Matrix.add_apply, Matrix.sub_apply, add_sq, sub_sq, mul_assoc,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1 h2
  rw [frobInner_def, frobNormSq_def, frobNormSq_def, abs_le]; exact ⟨by linarith, by linarith⟩

private lemma frobNormSq_outerVec {m n : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) : frobNormSq (outerVec u v) = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hdef : ∀ i j, outerVec u v i j = u i * v j := fun _ _ ↦ rfl
  simp only [frobNormSq_def, hdef, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

private lemma norm_toEuclideanLin_sq_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖A.toEuclideanLin x‖ ^ 2 ≤ frobNormSq A * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, frobNormSq_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun j ↦ A i j) (fun j ↦ x.ofLp j)
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hcs

private lemma norm_toEuclideanLin_le_frob {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ ≤ (Real.sqrt (frobNormSq A) + 1) * ‖x‖ := by
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ ((Real.sqrt (frobNormSq A) + 1) * ‖x‖) ^ 2 := by
    calc ‖A.toEuclideanLin x‖ ^ 2 ≤ frobNormSq A * ‖x‖ ^ 2 := norm_toEuclideanLin_sq_le A x
      _ = (Real.sqrt (frobNormSq A) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg A)]
      _ ≤ ((Real.sqrt (frobNormSq A) + 1) * ‖x‖) ^ 2 := by
          gcongr; linarith only [Real.sqrt_nonneg (frobNormSq A)]
  nlinarith only [hsq, norm_nonneg (A.toEuclideanLin x),
    mul_nonneg (add_nonneg (Real.sqrt_nonneg (frobNormSq A)) zero_le_one) (norm_nonneg x)]

private lemma inner_matrixRow_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ⟪v, matrixRow A i⟫_ℝ = (A.toEuclideanLin v).ofLp i := by
  have hrow : ∀ j, (matrixRow A i).ofLp j = A i j := fun _ ↦ rfl
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hrow,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma sum_inner_matrixRow_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin m, ⟪v, matrixRow A i⟫_ℝ ^ 2 = ‖A.toEuclideanLin v‖ ^ 2 := by
  simp only [inner_matrixRow_eq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

private lemma sum_norm_matrixRow_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin m, ‖matrixRow A i‖ ^ 2 = frobNormSq A := by
  have hrow : ∀ i j, (matrixRow A i).ofLp j = A i j := fun _ _ ↦ rfl
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, hrow, frobNormSq_def]

private lemma hasDerivAt_matrix_sub {m n : ℕ} {A B : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {A' B' : Matrix (Fin m) (Fin n) ℝ} {s : ℝ}
    (hA : HasDerivAt A A' s) (hB : HasDerivAt B B' s) :
    HasDerivAt (fun τ ↦ A τ - B τ) (A' - B') s := by
  change HasDerivAt (fun τ (i : Fin m) (j : Fin n) ↦ A τ i j - B τ i j)
    (fun i j ↦ A' i j - B' i j) s
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j).sub
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hB i) j)

private lemma hasDerivAt_frobNormSq {m n : ℕ} {M M' : ℝ → Matrix (Fin m) (Fin n) ℝ} {s : ℝ}
    (hM : HasDerivAt M (M' s) s) :
    HasDerivAt (fun τ ↦ frobNormSq (M τ)) (2 * frobInner (M s) (M' s)) s := by
  have hsum := HasDerivAt.sum fun (i : Fin m) (_ : i ∈ Finset.univ) ↦
    HasDerivAt.sum fun (j : Fin n) (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).pow 2
  have hfn : (∑ i : Fin m, ∑ j : Fin n, (fun τ ↦ M τ i j) ^ 2) = fun τ ↦ frobNormSq (M τ) := by
    ext τ; simp [frobNormSq_def, Finset.sum_apply]
  rw [hfn] at hsum; convert hsum using 1
  rw [frobInner_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring

private lemma frobNormSq_sub_le_of_hasDerivAt {m n : ℕ} {M M' : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hM : ∀ s ∈ Icc a b, HasDerivAt M (M' s) s ∧ frobNormSq (M' s) ≤ K ^ 2) :
    frobNormSq (M b - M a) ≤ (K * (b - a)) ^ 2 := by
  let toVec : Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m × Fin n) :=
    fun A ↦ WithLp.toLp 2 (fun ij : Fin m × Fin n ↦ A ij.1 ij.2)
  have hnorm_sq : ∀ A : Matrix (Fin m) (Fin n) ℝ, ‖toVec A‖ ^ 2 = frobNormSq A := fun A ↦ by
    simp only [toVec, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, frobNormSq_def]
    exact Fintype.sum_prod_type (fun ij : Fin m × Fin n ↦ (A ij.1 ij.2) ^ 2)
  let e : (Fin m × Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m × Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin m × Fin n → ℝ)).symm.toLinearMap.toContinuousLinearMap
  have hderiv : ∀ s ∈ Icc a b, HasDerivAt (fun τ ↦ toVec (M τ)) (toVec (M' s)) s := fun s hs ↦ by
    have hc : HasDerivAt (fun τ (ij : Fin m × Fin n) ↦ M τ ij.1 ij.2)
        (fun ij : Fin m × Fin n ↦ M' s ij.1 ij.2) s := by
      rw [hasDerivAt_pi]; intro ij
      exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (hM s hs).1 ij.1) ij.2
    exact e.hasFDerivAt.comp_hasDerivAt s hc
  have hbound : ∀ s ∈ Icc a b, ‖toVec (M' s)‖ ≤ K := fun s hs ↦ by
    have hsq : ‖toVec (M' s)‖ ^ 2 ≤ K ^ 2 := (hnorm_sq (M' s)).le.trans (hM s hs).2
    nlinarith only [hsq, norm_nonneg (toVec (M' s)), hK]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hbound (convex_Icc a b)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hmv
  have hsub_eq : toVec (M b) - toVec (M a) = toVec (M b - M a) := by
    apply WithLp.ofLp_injective; ext ij; rfl
  rw [hsub_eq] at hmv
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hmv 2
  rwa [hnorm_sq] at hsq

/-- Rayleigh-quotient spectral bounds `p_min * ‖v‖^2 ≤ vᵀ P v ≤ p_max * ‖v‖^2` for a positive
definite symmetric matrix `P`. -/
lemma exists_pos_weightedNormSq_bounds {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    ∃ p_min > 0, ∃ p_max > 0, ∀ v : EuclideanSpace ℝ (Fin n),
      p_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq P v ∧
        Optimization.weightedNormSq P v ≤ p_max * ‖v‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn; refine ⟨1, zero_lt_one, 1, zero_lt_one, fun v ↦ ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0; subst hv; simp
  · have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ Optimization.weightedNormSq P u
    have hf_cont : Continuous f := by
      have heq : f = fun u ↦ ⟪u, P.toEuclideanLin u⟫_ℝ := by
        ext u; exact Optimization.weightedNormSq_def P u
      rw [heq]; exact continuous_id.inner P.toEuclideanLin.toContinuousLinearMap.continuous
    have hs_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hs_ne hf_cont.continuousOn
    obtain ⟨u_max, hu_max_mem, hu_max⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn hs_ne hf_cont.continuousOn
    have hu_min_ne : u_min ≠ 0 := by
      intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu_min_mem
      norm_num at hu_min_mem
    have hp_min : 0 < f u_min := Optimization.weightedNormSq_pos hP hu_min_ne
    refine ⟨f u_min, hp_min, f u_max, hp_min.trans_le (hu_min hu_max_mem), fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set u : EuclideanSpace ℝ (Fin n) := (‖v‖)⁻¹ • v
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have hscale : Optimization.weightedNormSq P v = ‖v‖ ^ 2 * f u := by
        have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']
        conv_lhs => rw [hv_eq, Optimization.weightedNormSq_smul]
      rw [hscale]
      exact ⟨(mul_le_mul_of_nonneg_right (hu_min hu_mem) (sq_nonneg ‖v‖)).trans_eq (mul_comm _ _),
        (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (hu_max hu_mem) (sq_nonneg ‖v‖))⟩

/-- Strict upper bound `(∑ i, ∑ j, if mask i j then |w i j| else 0) + 1` on masked weights. -/
noncomputable def wMax {m n : ℕ} (mask : Fin m → Fin n → Bool) (w : Fin m → Fin n → ℝ) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin n, if mask i j then |w i j| else 0) + 1

/-- Positivity of `wMax mask w`. -/
lemma wMax_pos {m n : ℕ} (mask : Fin m → Fin n → Bool) (w : Fin m → Fin n → ℝ) :
    0 < wMax mask w :=
  add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    zero_lt_one

/-- Componentwise upper bound `w i j ≤ wMax mask w` wherever `mask i j = true`. -/
lemma le_wMax {m n : ℕ} (mask : Fin m → Fin n → Bool) (w : Fin m → Fin n → ℝ)
    {i : Fin m} {j : Fin n} (hm : mask i j = true) :
    w i j ≤ wMax mask w := by
  have h1 : |w i j| ≤ ∑ j' : Fin n, if mask i j' then |w i j'| else 0 := by
    simpa [hm] using Finset.single_le_sum (f := fun j' ↦ if mask i j' then |w i j'| else 0)
      (fun j' _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j)
  have h2 : (∑ j' : Fin n, if mask i j' then |w i j'| else 0) ≤
      ∑ i' : Fin m, ∑ j' : Fin n, if mask i' j' then |w i' j'| else 0 :=
    Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin n, if mask i' j' then |w i' j'| else 0)
      (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ by split_ifs <;> positivity)
      (Finset.mem_univ i)
  exact (le_abs_self (w i j)).trans ((h1.trans h2).trans (le_add_of_nonneg_right zero_le_one))

private lemma frobNormSq_blockMaskMul_le {m n : ℕ} (mask : Fin m → Fin n → Bool)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq (blockMaskMul mask A) ≤ frobNormSq A := by
  simp only [frobNormSq_def, blockMaskMul_apply]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  cases mask i j <;> simp [sq_nonneg]

private lemma blockWeightMul_sub {m n : ℕ} (w : Fin m → Fin n → ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    blockWeightMul w (A - B) = blockWeightMul w A - blockWeightMul w B := by
  ext i j; simp [blockWeightMul_apply, mul_sub]

private lemma frobNormSq_blockWeightMul_ge {m n : ℕ} (mask : Fin m → Fin n → Bool)
    {w : Fin m → Fin n → ℝ} {w_min : ℝ} (hw_min : 0 < w_min)
    (hw_lo : ∀ i j, mask i j = true → w_min ≤ w i j)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, mask i j = false → A i j = 0) :
    w_min ^ 2 * frobNormSq A ≤ frobNormSq (blockWeightMul w A) := by
  simp only [frobNormSq_def, blockWeightMul_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  cases hm : mask i j
  · simp [hA i j hm]
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw_min.le (hw_lo i j hm) 2) (sq_nonneg _)

private lemma frobNormSq_blockWeightMul_le {m n : ℕ} (mask : Fin m → Fin n → Bool)
    {w : Fin m → Fin n → ℝ} {w_min w_max : ℝ} (hw_min : 0 < w_min)
    (hw_lo : ∀ i j, mask i j = true → w_min ≤ w i j)
    (hw_hi : ∀ i j, mask i j = true → w i j ≤ w_max)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, mask i j = false → A i j = 0) :
    frobNormSq (blockWeightMul w A) ≤ w_max ^ 2 * frobNormSq A := by
  simp only [frobNormSq_def, blockWeightMul_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  cases hm : mask i j
  · simp [hA i j hm]
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hw_min.le.trans (hw_lo i j hm)) (hw_hi i j hm) 2) (sq_nonneg _)

private lemma blockFrobSq_masked_le {m n : ℕ} (mask : Fin m → Fin n → Bool)
    {w : Fin m → Fin n → ℝ} {w_max : ℝ} (hw_hi : ∀ i j, mask i j = true → w i j ≤ w_max)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, mask i j = false → A i j = 0) :
    blockFrobSq w A ≤ w_max * frobNormSq A := by
  simp only [blockFrobSq_def, frobNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  cases hm : mask i j
  · simp [hA i j hm]
  · exact mul_le_mul_of_nonneg_right (hw_hi i j hm) (sq_nonneg _)

/-- Lower quadratic coercivity bound for `blockHotLyapunov` in terms of `adaptiveErrorNormSq`. -/
lemma hotLyapunov_lower {n_x n_u p : ℕ} {P : Matrix (Fin n_x) (Fin n_x) ℝ}
    (mask : Fin n_u → Fin p → Bool) {w : Fin n_u → Fin p → ℝ} {p_min w_min γ : ℝ}
    (hw_min : 0 < w_min) (hγ : 0 < γ)
    (hP_lo : ∀ v : EuclideanSpace ℝ (Fin n_x), p_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq P v)
    (hw_lo : ∀ i j, mask i j = true → w_min ≤ w i j)
    (e_u : EuclideanSpace ℝ (Fin n_x)) {Ξ_a Θ_tilde : Matrix (Fin n_u) (Fin p) ℝ}
    (hΞ : ∀ i j, mask i j = false → Ξ_a i j = 0)
    (hΘ : ∀ i j, mask i j = false → Θ_tilde i j = 0) :
    min p_min (w_min / (3 * γ)) * adaptiveErrorNormSq e_u Ξ_a Θ_tilde ≤
      blockHotLyapunov P w γ e_u Ξ_a Θ_tilde := by
  have hP_hi : ∀ v : EuclideanSpace ℝ (Fin n_x),
      Optimization.weightedNormSq P v ≤ (Real.sqrt (frobNormSq P) + 1) * ‖v‖ ^ 2 := fun v ↦ by
    rw [Optimization.weightedNormSq_def]
    calc ⟪v, P.toEuclideanLin v⟫_ℝ
        ≤ ‖v‖ * ‖P.toEuclideanLin v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖v‖ * ((Real.sqrt (frobNormSq P) + 1) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_frob P v) (norm_nonneg v)
      _ = (Real.sqrt (frobNormSq P) + 1) * ‖v‖ ^ 2 := by ring
  exact (blockHotLyapunov_masked_bounds mask hw_min (wMax_pos mask w) hγ hP_lo hP_hi
    hw_lo (fun _ _ hm ↦ le_wMax mask w hm) hΞ hΘ).1

/-- Upper quadratic coercivity bound for `blockHotLyapunov` in terms of `adaptiveErrorNormSq`. -/
lemma hotLyapunov_upper {n_x n_u p : ℕ} {P : Matrix (Fin n_x) (Fin n_x) ℝ}
    (mask : Fin n_u → Fin p → Bool) {w : Fin n_u → Fin p → ℝ} {p_max w_max γ : ℝ}
    (hw_max : 0 < w_max) (hγ : 0 < γ)
    (hP_hi : ∀ v : EuclideanSpace ℝ (Fin n_x), Optimization.weightedNormSq P v ≤ p_max * ‖v‖ ^ 2)
    (hw_hi : ∀ i j, mask i j = true → w i j ≤ w_max)
    (e_u : EuclideanSpace ℝ (Fin n_x)) {Ξ_a Θ_tilde : Matrix (Fin n_u) (Fin p) ℝ}
    (hΞ : ∀ i j, mask i j = false → Ξ_a i j = 0)
    (hΘ : ∀ i j, mask i j = false → Θ_tilde i j = 0) :
    blockHotLyapunov P w γ e_u Ξ_a Θ_tilde ≤
      max p_max (3 * w_max / γ) * adaptiveErrorNormSq e_u Ξ_a Θ_tilde := by
  have hdiff_mask : ∀ i j, mask i j = false → (Θ_tilde - Ξ_a) i j = 0 := fun i j hm ↦ by
    simp [hΘ i j hm, hΞ i j hm]
  have hw1 := blockFrobSq_masked_le mask hw_hi hΞ
  have hw2 := blockFrobSq_masked_le mask hw_hi hdiff_mask
  have hsum_le : frobNormSq Ξ_a + frobNormSq (Θ_tilde - Ξ_a) ≤
      3 * (frobNormSq Ξ_a + frobNormSq Θ_tilde) := by
    linarith only [frobNormSq_sub_le Θ_tilde Ξ_a, frobNormSq_nonneg Ξ_a, frobNormSq_nonneg Θ_tilde]
  have hlam_term : (1 / γ) * blockFrobSq w Ξ_a + (1 / γ) * blockFrobSq w (Θ_tilde - Ξ_a) ≤
      (3 * w_max / γ) * (frobNormSq Ξ_a + frobNormSq Θ_tilde) := by
    have h3 := mul_le_mul_of_nonneg_left (add_le_add hw1 hw2) (div_nonneg zero_le_one hγ.le)
    have h4 := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hw_max.le hγ.le)
    have heq1 : (w_max / γ) * (frobNormSq Ξ_a + frobNormSq (Θ_tilde - Ξ_a)) =
        (1 / γ) * (w_max * frobNormSq Ξ_a) + (1 / γ) * (w_max * frobNormSq (Θ_tilde - Ξ_a)) := by
      field_simp [hγ.ne']
    have heq2 : (w_max / γ) * (3 * (frobNormSq Ξ_a + frobNormSq Θ_tilde)) =
        (3 * w_max / γ) * (frobNormSq Ξ_a + frobNormSq Θ_tilde) := by field_simp [hγ.ne']
    rw [mul_add, mul_add] at h3; exact (h3.trans_eq heq1.symm).trans (h4.trans_eq heq2)
  have he_term := mul_le_mul_of_nonneg_right (le_max_left p_max (3 * w_max / γ)) (sq_nonneg ‖e_u‖)
  have hp_term := mul_le_mul_of_nonneg_right (le_max_right p_max (3 * w_max / γ))
    (add_nonneg (frobNormSq_nonneg Ξ_a) (frobNormSq_nonneg Θ_tilde))
  rw [adaptiveErrorNormSq_def, blockHotLyapunov_def]
  linarith only [hP_hi e_u, he_term, hlam_term, hp_term]

private lemma pointwise_le_of_intervalIntegral_le {f f' : ℝ → ℝ} {a T B η : ℝ}
    (hT : 0 < T) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hf_nonneg : ∀ τ ∈ Icc a (a + T), 0 ≤ f τ)
    (hf' : ∀ τ ∈ Icc a (a + T), HasDerivAt f (f' τ) τ ∧ |f' τ| ≤ B)
    (hint : ∫ τ in a..(a + T), f τ ≤ η) :
    ∀ τ ∈ Icc a (a + T), f τ ≤ η / T + (2 * B + 1) * Real.sqrt (η / (B + 1)) := by
  have hf_cont : ContinuousOn f (Icc a (a + T)) :=
    fun τ hτ ↦ (hf' τ hτ).1.continuousAt.continuousWithinAt
  have hlip : ∀ s₁ ∈ Icc a (a + T), ∀ s₂ ∈ Icc a (a + T), |f s₂ - f s₁| ≤ B * |s₂ - s₁| :=
    fun s₁ hs₁ s₂ hs₂ ↦ by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hf' s hs).1.hasDerivWithinAt) (fun s hs ↦ (hf' s hs).2)
        (convex_Icc a (a + T)) hs₁ hs₂
  intro τ₀ hτ₀
  set r : ℝ := Real.sqrt (η / (B + 1))
  have hr_sq : r ^ 2 = η / (B + 1) := Real.sq_sqrt (div_nonneg hη (by linarith only [hB]))
  by_cases hη0 : η = 0
  · subst hη0
    have hnonneg_ae : 0 ≤ᵐ[volume.restrict (Ioc a (a + T))] f :=
      (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ ↦
        hf_nonneg τ (Ioc_subset_Icc_self hτ))
    have hint0 : ∫ τ in Ioc a (a + T), f τ ≤ 0 := by
      rwa [intervalIntegral.integral_of_le (by linarith only [hT])] at hint
    have hzero_ae : ∀ᵐ τ ∂volume.restrict (Ioc a (a + T)), f τ = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg_ae
        ((hf_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self)).mp
        (le_antisymm hint0 (integral_nonneg_of_ae hnonneg_ae))
    have hzero_Ioc : ∀ τ ∈ Ioc a (a + T), f τ = 0 :=
      Measure.eqOn_Ioc_of_ae_eq volume hzero_ae (hf_cont.mono Ioc_subset_Icc_self)
        continuousOn_const
    have hlim : f τ₀ = 0 := by
      by_cases hτ_eq : τ₀ = a
      · subst τ₀
        have hseq : Tendsto (fun n : ℕ ↦ a + T / ((n : ℝ) + 1)) atTop (𝓝 a) := by
          simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
        have hmem : ∀ n : ℕ, a + T / ((n : ℝ) + 1) ∈ Ioc a (a + T) := fun n ↦ by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
          exact ⟨by linarith only [div_pos hT (by linarith only [hn1] : (0 : ℝ) < (n : ℝ) + 1)],
            by linarith only [div_le_self hT.le hn1]⟩
        have hf_seq : Tendsto (fun n : ℕ ↦ f (a + T / ((n : ℝ) + 1))) atTop (𝓝 (f a)) :=
          (hf_cont a hτ₀).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
              (Eventually.of_forall fun n ↦ Ioc_subset_Icc_self (hmem n)))
        rw [show (fun n : ℕ ↦ f (a + T / ((n : ℝ) + 1))) = fun _ ↦ 0 from
          funext fun n ↦ hzero_Ioc _ (hmem n)] at hf_seq
        exact tendsto_nhds_unique hf_seq tendsto_const_nhds
      · exact hzero_Ioc τ₀ ⟨lt_of_le_of_ne hτ₀.1 (Ne.symm hτ_eq), hτ₀.2⟩
    simp [hlim, r]
  · have hη_pos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hη_pos (by linarith only [hB]))
    set δ : ℝ := min T r; have hδ_pos : 0 < δ := lt_min hT hr_pos
    set u : ℝ := if τ₀ ≤ a + T - δ then τ₀ else a + T - δ
    have hu_mem : u ∈ Icc a (a + T - δ) := by
      dsimp only [u]; split_ifs with hle
      · exact ⟨hτ₀.1, hle⟩
      · exact ⟨by linarith only [min_le_left T r], le_rfl⟩
    have hsub_u : Icc u (u + δ) ⊆ Icc a (a + T) := fun s hs ↦
      ⟨hu_mem.1.trans hs.1, hs.2.trans (by linarith only [hu_mem.2])⟩
    have hdist_u : ∀ s ∈ Icc u (u + δ), |s - τ₀| ≤ δ := fun s hs ↦ by
      rw [abs_le]; dsimp only [u] at hs; split_ifs at hs with hle <;> constructor <;>
        linarith only [hs.1, hs.2, hτ₀.1, hτ₀.2, hle]
    have hint1 : δ * (f τ₀ - B * δ) ≤ ∫ s in u..(u + δ), f s := by
      have hm := intervalIntegral.integral_mono_on (by linarith only [hδ_pos])
        (intervalIntegrable_const (c := f τ₀ - B * δ))
        ((hf_cont.mono hsub_u).intervalIntegrable_of_Icc (μ := volume) (by linarith only [hδ_pos]))
        fun s hs ↦ by
          linarith only [(abs_le.mp (hlip τ₀ hτ₀ s (hsub_u hs))).1,
            mul_le_mul_of_nonneg_left (hdist_u s hs) hB]
      rwa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hm
    have hint2 : ∫ s in u..(u + δ), f s ≤ ∫ s in a..(a + T), f s := by
      rw [intervalIntegral.integral_of_le (by linarith only [hδ_pos]),
        intervalIntegral.integral_of_le (by linarith only [hT])]
      exact setIntegral_mono_set
        ((hf_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (Eventually.of_forall fun s hs ↦ hf_nonneg s (Ioc_subset_Icc_self hs)))
        (Ioc_subset_Ioc hu_mem.1 (by linarith only [hu_mem.2])).eventuallySubset
    have hint_le : δ * (f τ₀ - B * δ) ≤ η := hint1.trans (hint2.trans hint)
    rcases le_total T r with hTr | hrT
    · have hδ_eq : δ = T := min_eq_left hTr
      rw [hδ_eq] at hint_le
      have hdiv : f τ₀ - B * T ≤ η / T := (le_div_iff₀' hT).mpr hint_le
      have hBT : B * T ≤ (2 * B + 1) * r := by nlinarith only [hB, hT, hr_pos, hTr]
      linarith only [hdiv, hBT]
    · have hδ_eq : δ = r := min_eq_right hrT
      rw [hδ_eq] at hint_le
      have hdiv : f τ₀ - B * r ≤ η / r := (le_div_iff₀' hr_pos).mpr hint_le
      have hη_div : η / r = (B + 1) * r := by
        rw [show η = (B + 1) * r ^ 2 by rw [hr_sq]; field_simp [(by linarith only [hB] : B + 1 ≠
          0)]]
        field_simp [hr_pos.ne']
      linarith only [hdiv, hη_div, hr_pos, div_nonneg hη hT.le]

private lemma norm_deriv_le_of_norm_le_of_deriv_lipschitz {n : ℕ}
    {f f' : ℝ → EuclideanSpace ℝ (Fin n)} {a T D r : ℝ}
    (hT : 0 < T) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hf : ∀ τ ∈ Icc a (a + T), HasDerivAt f (f' τ) τ ∧ ‖f τ‖ ≤ Real.sqrt r)
    (hf'_lip : ∀ s₁ ∈ Icc a (a + T), ∀ s₂ ∈ Icc a (a + T), ‖f' s₂ - f' s₁‖ ≤ D * |s₂ - s₁|) :
    ∀ τ ∈ Icc a (a + T),
      ‖f' τ‖ ≤ 4 * Real.sqrt r / T + (D + 2) * Real.sqrt (Real.sqrt r) := by
  intro τ hτ
  set s_r : ℝ := Real.sqrt r; have hs_r_nonneg : 0 ≤ s_r := Real.sqrt_nonneg r
  set q_r : ℝ := Real.sqrt s_r; have hq_r_sq : q_r ^ 2 = s_r := Real.sq_sqrt hs_r_nonneg
  set σ : ℝ := if τ ≤ a + T / 2 then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  by_cases hr0 : r = 0
  · subst hr0
    have hf0 : ∀ s ∈ Icc a (a + T), f s = 0 := fun s hs ↦
      norm_le_zero_iff.mp ((hf s hs).2.trans (by simp [s_r]))
    let step : ℕ → ℝ := fun k ↦ σ * ((T / 2) / ((k : ℝ) + 1))
    have hstep_ne : ∀ k : ℕ, step k ≠ 0 := fun k ↦
      mul_ne_zero (abs_ne_zero.mp (by linarith only [hσ_abs]))
        (div_pos (half_pos hT) (by linarith only [Nat.cast_nonneg (α := ℝ) k])).ne'
    have hstep_mem : ∀ k : ℕ, τ + step k ∈ Icc a (a + T) := fun k ↦ by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) k]
      have hpos : 0 < (T / 2) / ((k : ℝ) + 1) := div_pos (half_pos hT) (by linarith only [hk1])
      have hle : (T / 2) / ((k : ℝ) + 1) ≤ T / 2 := div_le_self (half_pos hT).le hk1
      dsimp only [step, σ]; split_ifs with hleτ <;> constructor <;>
        linarith only [hτ.1, hτ.2, hpos, hle, hT, hleτ]
    have hstep_tendsto : Tendsto step atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [step] using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
        (Eventually.of_forall hstep_ne)
    have hsl := (hf τ hτ).1.tendsto_slope_zero.comp hstep_tendsto
    change Tendsto (fun k ↦ (step k)⁻¹ • (f (τ + step k) - f τ)) atTop (𝓝 (f' τ)) at hsl
    rw [show (fun k ↦ (step k)⁻¹ • (f (τ + step k) - f τ)) = fun _ ↦ 0 from
      funext fun k ↦ by rw [hf0 _ (hstep_mem k), hf0 τ hτ, sub_self, smul_zero]] at hsl
    simp [tendsto_nhds_unique hsl tendsto_const_nhds, s_r, q_r]
  · have hq_r_pos : 0 < q_r :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne hr (Ne.symm hr0)))
    set h : ℝ := min (T / 2) q_r; have hh_pos : 0 < h := lt_min (half_pos hT) hq_r_pos
    have hτ2_mem : τ + σ * h ∈ Icc a (a + T) := by
      dsimp only [σ]; split_ifs with hle <;> constructor <;>
        linarith only [hτ.1, hτ.2, hh_pos, min_le_left (T / 2) q_r, hT, hle]
    have hsub_uIcc : uIcc τ (τ + σ * h) ⊆ Icc a (a + T) :=
      (convex_Icc a (a + T)).ordConnected.uIcc_subset hτ hτ2_mem
    have hf'_cont : ContinuousOn f' (Icc a (a + T)) :=
      Metric.continuousOn_iff.mpr fun x hx ε hε ↦ by
        have hpos : 0 < ε / (D + 1) := div_pos hε (by linarith only [hD])
        refine ⟨ε / (D + 1), hpos, fun y hy hdist ↦ ?_⟩
        rw [dist_eq_norm] at hdist ⊢
        have habs : |y - x| < ε / (D + 1) := by rwa [Real.norm_eq_abs] at hdist
        calc ‖f' y - f' x‖ ≤ D * |y - x| := hf'_lip x hx y hy
          _ < (D + 1) * (ε / (D + 1)) := by nlinarith only [hD, habs, hpos]
          _ = ε := mul_div_cancel₀ _ (by linarith only [hD])
    have hftc : ∫ s in τ..(τ + σ * h), f' s = f (τ + σ * h) - f τ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ (hf s (hsub_uIcc hs)).1) ((hf'_cont.mono hsub_uIcc).intervalIntegrable)
    have hrem_int : ∫ s in τ..(τ + σ * h), (f' s - f' τ) =
        (f (τ + σ * h) - f τ) - (σ * h) • f' τ := by
      rw [intervalIntegral.integral_sub ((hf'_cont.mono hsub_uIcc).intervalIntegrable)
        intervalIntegrable_const, hftc, intervalIntegral.integral_const, add_sub_cancel_left]
    have hrem_norm : ‖∫ s in τ..(τ + σ * h), (f' s - f' τ)‖ ≤ D * h ^ 2 := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := D * h) fun s hs ↦ by
        have hs_mem : s ∈ uIcc τ (τ + σ * h) := uIoc_subset_uIcc hs
        have hdist : |s - τ| ≤ h := by
          rcases Set.mem_uIcc.mp hs_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
            nlinarith only [(abs_le.mp hσ_abs.le).2, hh_pos, h2]
          · rw [abs_of_nonpos (sub_nonpos.mpr h2)]
            nlinarith only [(abs_le.mp hσ_abs.le).1, hh_pos, h1]
        exact (hf'_lip τ hτ s (hsub_uIcc hs_mem)).trans (mul_le_mul_of_nonneg_left hdist hD)
      rw [show |(τ + σ * h) - τ| = h by
        rw [add_sub_cancel_left, abs_mul, hσ_abs, abs_of_pos hh_pos, one_mul]] at h1
      linarith only [h1, show D * h * h = D * h ^ 2 by ring]
    have hstep_norm : h * ‖f' τ‖ ≤ 2 * s_r + D * h ^ 2 := by
      have heq : (σ * h) • f' τ =
          (f (τ + σ * h) - f τ) - ∫ s in τ..(τ + σ * h), (f' s - f' τ) := by rw [hrem_int]; abel
      have hn1 : ‖(σ * h) • f' τ‖ = h * ‖f' τ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ_abs, abs_of_pos hh_pos, one_mul]
      have hn2 : ‖f (τ + σ * h) - f τ‖ ≤ 2 * s_r :=
        (norm_sub_le _ _).trans (by linarith only [(hf _ hτ2_mem).2, (hf τ hτ).2])
      calc h * ‖f' τ‖ = ‖(σ * h) • f' τ‖ := hn1.symm
        _ ≤ ‖f (τ + σ * h) - f τ‖ + ‖∫ s in τ..(τ + σ * h), (f' s - f' τ)‖ := by
            rw [heq]; exact norm_sub_le _ _
        _ ≤ 2 * s_r + D * h ^ 2 := add_le_add hn2 hrem_norm
    have hdiv : ‖f' τ‖ ≤ 2 * s_r / h + D * h := by
      rw [div_add' _ _ _ hh_pos.ne', le_div_iff₀ hh_pos]
      linarith only [hstep_norm, show 2 * s_r + D * h * h = 2 * s_r + D * h ^ 2 by ring]
    rcases le_total (T / 2) q_r with hTq | hqT
    · have hh_eq : h = T / 2 := min_eq_left hTq
      rw [hh_eq] at hdiv
      have hterm1 : 2 * s_r / (T / 2) = 4 * s_r / T := by field_simp [hT.ne']; ring
      have hterm2 : D * (T / 2) ≤ (D + 2) * q_r := by nlinarith only [hD, hq_r_pos, hTq]
      linarith only [hdiv, hterm1, hterm2]
    · have hh_eq : h = q_r := min_eq_right hqT
      rw [hh_eq] at hdiv
      have hterm1 : 2 * s_r / q_r = 2 * q_r := by rw [← hq_r_sq]; field_simp [hq_r_pos.ne']
      have hterm2 : 0 ≤ 4 * s_r / T := div_nonneg (mul_nonneg (by positivity) hs_r_nonneg) hT.le
      linarith only [hdiv, hterm1, hterm2]

/-- Monotone non-increase of `blockHotLyapunov` along any `IsHOTPESystem` trajectory on
`[t₀, ∞)`. -/
lemma hotLyapunov_antitone {n_x n_u p : ℕ}
    {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {mask : Fin n_u → Fin p → Bool} {w : Fin n_u → Fin p → ℝ} {w_min γ β μ c_e c_θ t₀ : ℝ}
    {Φ_a : ℝ → EuclideanSpace ℝ (Fin p)} {e_u : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {Ξ_a Θ_tilde : ℝ → Matrix (Fin n_u) (Fin p) ℝ}
    (hsys : IsHOTPESystem A_m P Q B_p mask w w_min γ β μ c_e c_θ t₀ Φ_a e_u Ξ_a Θ_tilde) :
    AntitoneOn (fun s ↦ blockHotLyapunov P w γ (e_u s) (Ξ_a s) (Θ_tilde s)) (Ici t₀) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici t₀) ?_ ?_ ?_
  · intro s hs; exact (hsys.lyap_decay s hs).choose_spec.1.continuousAt.continuousWithinAt
  · intro s hs; obtain ⟨_, hdV, _⟩ := hsys.lyap_decay s (interior_subset hs)
    exact hdV.differentiableAt.differentiableWithinAt
  · intro s hs; obtain ⟨_, hdV, hdec⟩ := hsys.lyap_decay s (interior_subset hs); rw [hdV.deriv]
    have hce' := hsys.c_e_pos; have hcθ' := hsys.c_θ_pos
    nlinarith [sq_nonneg ‖e_u s‖, frobNormSq_nonneg (Θ_tilde s - Ξ_a s)]

private lemma isHOTPESystem_hasDerivAt_Ξ_a {n_x n_u p : ℕ}
    {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {mask : Fin n_u → Fin p → Bool} {w : Fin n_u → Fin p → ℝ} {w_min γ β μ c_e c_θ t₀ : ℝ}
    {Φ_a : ℝ → EuclideanSpace ℝ (Fin p)} {e_u : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {Ξ_a Θ_tilde : ℝ → Matrix (Fin n_u) (Fin p) ℝ}
    (hsys : IsHOTPESystem A_m P Q B_p mask w w_min γ β μ c_e c_θ t₀ Φ_a e_u Ξ_a Θ_tilde)
    (t : ℝ) (ht : t ≥ t₀) :
    HasDerivAt Ξ_a
      (blockMaskMul mask ((-γ) • outerVec ((B_pᵀ * P).toEuclideanLin (e_u t)) (Φ_a t))) t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  cases hm : mask i j
  · rw [blockMaskMul_apply, ite_eq_right_iff.mpr fun h ↦ absurd (hm ▸ h) Bool.false_ne_true,
      show (fun s ↦ Ξ_a s i j) = fun _ ↦ 0 from funext fun s ↦ hsys.mask_Ξ s i j hm]
    exact hasDerivAt_const t 0
  · rw [blockMaskMul_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    simpa only [Matrix.smul_apply, outerVec_apply, smul_eq_mul, mul_assoc] using
      hsys.hasDerivAt_Ξ_a t ht i j hm

private lemma isHOTPESystem_hasDerivAt_Θ_tilde {n_x n_u p : ℕ}
    {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {mask : Fin n_u → Fin p → Bool} {w : Fin n_u → Fin p → ℝ} {w_min γ β μ c_e c_θ t₀ : ℝ}
    {Φ_a : ℝ → EuclideanSpace ℝ (Fin p)} {e_u : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {Ξ_a Θ_tilde : ℝ → Matrix (Fin n_u) (Fin p) ℝ}
    (hsys : IsHOTPESystem A_m P Q B_p mask w w_min γ β μ c_e c_θ t₀ Φ_a e_u Ξ_a Θ_tilde)
    (t : ℝ) (ht : t ≥ t₀) :
    HasDerivAt Θ_tilde ((-β * (1 + μ * ‖Φ_a t‖ ^ 2)) • (Θ_tilde t - Ξ_a t)) t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  cases hm : mask i j
  · rw [show (fun s ↦ Θ_tilde s i j) = fun _ ↦ 0 from funext fun s ↦ hsys.mask_Θ s i j hm,
      show ((-β * (1 + μ * ‖Φ_a t‖ ^ 2)) • (Θ_tilde t - Ξ_a t)) i j = 0 by
        simp [hsys.mask_Θ t i j hm, hsys.mask_Ξ t i j hm]]
    exact hasDerivAt_const t 0
  · simpa only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] using
      hsys.hasDerivAt_Θ_tilde t ht i j hm

private lemma continuousOn_matrix_Ici_of_hasDerivAt {m n : ℕ} {t₀ : ℝ}
    {M M' : ℝ → Matrix (Fin m) (Fin n) ℝ} (hM : ∀ t ≥ t₀, HasDerivAt M (M' t) t) :
    ContinuousOn M (Ici t₀) :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j t ht ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hM t ht) i) j).continuousAt.continuousWithinAt

private lemma continuousOn_matrix_entry {m n : ℕ} {M : ℝ → Matrix (Fin m) (Fin n) ℝ} {s : Set ℝ}
    (hM : ContinuousOn M s) (i : Fin m) (j : Fin n) :
    ContinuousOn (fun t ↦ M t i j) s :=
  (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hM)

private lemma continuousOn_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {A : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_block_integral_le {n_x n_u p : ℕ}
    {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {mask : Fin n_u → Fin p → Bool} {w : Fin n_u → Fin p → ℝ}
    {w_min γ β μ c_e c_θ t₀ L_φ : ℝ}
    {Φ_a Φ'_a : ℝ → EuclideanSpace ℝ (Fin p)} {e_u : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {Ξ_a Θ_tilde : ℝ → Matrix (Fin n_u) (Fin p) ℝ}
    (hsys : IsHOTPESystem A_m P Q B_p mask w w_min γ β μ c_e c_θ t₀ Φ_a e_u Ξ_a Θ_tilde)
    (hΦ' : ∀ t ≥ t₀, HasDerivAt Φ_a (Φ'_a t) t ∧ ‖Φ'_a t‖ ≤ L_φ)
    {t₁ T_pe V_max : ℝ} (ht₁ : t₀ ≤ t₁) (hT_pe : 0 < T_pe)
    (hV_nonneg : ∀ s, 0 ≤ blockHotLyapunov P w γ (e_u s) (Ξ_a s) (Θ_tilde s))
    (hVt1 : blockHotLyapunov P w γ (e_u t₁) (Ξ_a t₁) (Θ_tilde t₁) ≤ V_max)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ k ∈ Finset.range N,
      ∫ τ in (t₁ + (k : ℝ) * T_pe)..(t₁ + (k : ℝ) * T_pe + T_pe),
        (‖e_u τ‖ ^ 2 + frobNormSq (Θ_tilde τ - Ξ_a τ)) ≤
          V_max / (min c_e c_θ * (N : ℝ)) := by
  set V : ℝ → ℝ := fun s ↦ blockHotLyapunov P w γ (e_u s) (Ξ_a s) (Θ_tilde s)
  set g : ℝ → ℝ := fun s ↦ ‖e_u s‖ ^ 2 + frobNormSq (Θ_tilde s - Ξ_a s)
  set c_min : ℝ := min c_e c_θ
  have hc_min_pos : 0 < c_min := lt_min hsys.c_e_pos hsys.c_θ_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set eu' : ℝ → EuclideanSpace ℝ (Fin n_x) := fun s ↦
    A_m.toEuclideanLin (e_u s) +
      B_p.toEuclideanLin ((blockWeightMul w (Θ_tilde s)).toEuclideanLin (Φ_a s))
  set Xi' : ℝ → Matrix (Fin n_u) (Fin p) ℝ := fun s ↦
    blockMaskMul mask ((-γ) • outerVec ((B_pᵀ * P).toEuclideanLin (e_u s)) (Φ_a s))
  set Th' : ℝ → Matrix (Fin n_u) (Fin p) ℝ := fun s ↦
    (-β * (1 + μ * ‖Φ_a s‖ ^ 2)) • (Θ_tilde s - Ξ_a s)
  set dV_exp : ℝ → ℝ := fun s ↦
    (⟪eu' s, P.toEuclideanLin (e_u s)⟫_ℝ + ⟪e_u s, P.toEuclideanLin (eu' s)⟫_ℝ) +
      (1 / γ) * (2 * ∑ i : Fin n_u, ∑ j : Fin p, w i j * Ξ_a s i j * Xi' s i j) +
      (1 / γ) * (2 * ∑ i : Fin n_u, ∑ j : Fin p,
        w i j * (Θ_tilde s i j - Ξ_a s i j) * (Th' s i j - Xi' s i j))
  have hXi_deriv : ∀ s ≥ t₀, HasDerivAt Ξ_a (Xi' s) s := isHOTPESystem_hasDerivAt_Ξ_a hsys
  have hTh_deriv : ∀ s ≥ t₀, HasDerivAt Θ_tilde (Th' s) s := isHOTPESystem_hasDerivAt_Θ_tilde hsys
  have hdV_exp : ∀ s ≥ t₀, HasDerivAt V (dV_exp s) s := by
    intro s hs
    have hd1 : HasDerivAt (fun τ ↦ Optimization.weightedNormSq P (e_u τ))
        (⟪eu' s, P.toEuclideanLin (e_u s)⟫_ℝ + ⟪e_u s, P.toEuclideanLin (eu' s)⟫_ℝ) s := by
      have hi := (hsys.hasDerivAt_e_u s hs).inner ℝ
        (P.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
          (hsys.hasDerivAt_e_u s hs))
      convert hi using 1
      · ext τ; exact Optimization.weightedNormSq_def P (e_u τ)
      · exact add_comm _ _
    have hd_bfrob : ∀ (M M' : ℝ → Matrix (Fin n_u) (Fin p) ℝ), HasDerivAt M (M' s) s →
        HasDerivAt (fun τ ↦ blockFrobSq w (M τ))
          (2 * ∑ i : Fin n_u, ∑ j : Fin p, w i j * M s i j * M' s i j) s := fun M M' hM ↦ by
      have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
        HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
          ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).pow 2).const_mul (w i j)
      have hfn : (∑ i : Fin n_u, ∑ j : Fin p, fun y ↦ w i j * ((fun x ↦ M x i j) ^ 2) y) =
          fun τ ↦ blockFrobSq w (M τ) := by ext τ; simp [blockFrobSq_def, Finset.sum_apply]
      rw [hfn] at hsum; convert hsum using 1
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hd2 := (hd_bfrob Ξ_a Xi' (hXi_deriv s hs)).const_mul (1 / γ)
    have hdiff_d := hasDerivAt_matrix_sub (hTh_deriv s hs) (hXi_deriv s hs)
    have hd3 :=
      (hd_bfrob (fun τ ↦ Θ_tilde τ - Ξ_a τ) (fun τ ↦ Th' τ - Xi' τ) hdiff_d).const_mul (1 / γ)
    have hV_eq : V = fun τ ↦ Optimization.weightedNormSq P (e_u τ) +
        (1 / γ) * blockFrobSq w (Ξ_a τ) +
        (1 / γ) * blockFrobSq w (Θ_tilde τ - Ξ_a τ) := by
      ext τ; exact blockHotLyapunov_def _ _ _ _ _ _
    rw [hV_eq]; exact (hd1.add hd2).add hd3
  have hdV_exp_le : ∀ s ≥ t₀, dV_exp s ≤ -c_min * g s := fun s hs ↦ by
    obtain ⟨dV, hdV, hdec⟩ := hsys.lyap_decay s hs; rw [(hdV_exp s hs).unique hdV]
    have hce' : c_min ≤ c_e := min_le_left _ _; have hcθ' : c_min ≤ c_θ := min_le_right _ _
    nlinarith only [hdec, hce', hcθ', sq_nonneg ‖e_u s‖, frobNormSq_nonneg (Θ_tilde s - Ξ_a s)]
  have heu_c : ContinuousOn e_u (Ici t₀) :=
    fun s hs ↦ (hsys.hasDerivAt_e_u s hs).continuousAt.continuousWithinAt
  have hXi_c : ContinuousOn Ξ_a (Ici t₀) := continuousOn_matrix_Ici_of_hasDerivAt hXi_deriv
  have hTh_c : ContinuousOn Θ_tilde (Ici t₀) := continuousOn_matrix_Ici_of_hasDerivAt hTh_deriv
  have hΦ_c : ContinuousOn Φ_a (Ici t₀) :=
    fun s hs ↦ (hΦ' s hs).1.continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Ici t₀) := (heu_c.norm.pow 2).add fun s hs ↦
    (hasDerivAt_frobNormSq (M' := fun τ ↦ Th' τ - Xi' τ)
      (hasDerivAt_matrix_sub (hTh_deriv s hs) (hXi_deriv s hs))).continuousAt.continuousWithinAt
  have hdV_exp_cont : ContinuousOn dV_exp (Ici t₀) := by
    have hΦ_coord : ∀ j : Fin p, ContinuousOn (fun τ ↦ (Φ_a τ).ofLp j) (Ici t₀) := fun j ↦
      (continuous_apply j).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn hΦ_c)
    have hThΦ_c : ContinuousOn
        (fun τ ↦ (blockWeightMul w (Θ_tilde τ)).toEuclideanLin (Φ_a τ)) (Ici t₀) := by
      have hcoord : ContinuousOn
          (fun τ (i : Fin n_u) ↦ ∑ j : Fin p, (w i j * Θ_tilde τ i j) * (Φ_a τ).ofLp j)
          (Ici t₀) :=
        continuousOn_pi.mpr fun i ↦ continuousOn_finset_sum' _ fun j _ ↦
          (continuousOn_const.mul (continuousOn_matrix_entry hTh_c i j)).mul (hΦ_coord j)
      rw [show (fun τ ↦ (blockWeightMul w (Θ_tilde τ)).toEuclideanLin (Φ_a τ)) = fun τ ↦
          WithLp.toLp 2 (fun i : Fin n_u ↦ ∑ j : Fin p, (w i j * Θ_tilde τ i j) * (Φ_a τ).ofLp j)
        from funext fun τ ↦ by
          apply WithLp.ofLp_injective; ext i
          simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, blockWeightMul_apply]]
      exact (PiLp.continuous_toLp 2 _).comp_continuousOn hcoord
    have heu'_c : ContinuousOn eu' (Ici t₀) :=
      (A_m.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn heu_c).add
        (B_p.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn hThΦ_c)
    have hXi'_c : ContinuousOn Xi' (Ici t₀) := by
      have h1 : ContinuousOn (fun τ ↦ (B_pᵀ * P).toEuclideanLin (e_u τ)) (Ici t₀) :=
        (B_pᵀ * P).toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn heu_c
      refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
      rw [show (fun τ ↦ Xi' τ i j) = fun τ ↦
          if mask i j then (-γ) * (((B_pᵀ * P).toEuclideanLin (e_u τ)).ofLp i * (Φ_a τ).ofLp j)
          else 0 from funext fun τ ↦ by simp [Xi', blockMaskMul_apply, outerVec_apply]]
      cases mask i j
      · exact continuousOn_const
      · exact (continuousOn_const (c := -γ)).mul
          (((continuous_apply i).comp_continuousOn
            ((PiLp.continuous_ofLp 2 _).comp_continuousOn h1)).mul (hΦ_coord j))
    have hTh'_c : ContinuousOn Th' (Ici t₀) :=
      (continuousOn_const.mul (continuousOn_const.add
        (continuousOn_const.mul (hΦ_c.norm.pow 2)))).smul (hTh_c.sub hXi_c)
    have hsum1 : ContinuousOn (fun s ↦ ∑ i : Fin n_u, ∑ j : Fin p, w i j * Ξ_a s i j * Xi' s i j)
        (Ici t₀) :=
      continuousOn_finset_sum' _ fun i _ ↦ continuousOn_finset_sum' _ fun j _ ↦
        (continuousOn_const.mul (continuousOn_matrix_entry hXi_c i j)).mul
          (continuousOn_matrix_entry hXi'_c i j)
    have hsum2 : ContinuousOn
        (fun s ↦ ∑ i : Fin n_u, ∑ j : Fin p,
          w i j * (Θ_tilde s i j - Ξ_a s i j) * (Th' s i j - Xi' s i j)) (Ici t₀) :=
      continuousOn_finset_sum' _ fun i _ ↦ continuousOn_finset_sum' _ fun j _ ↦
        (continuousOn_const.mul (continuousOn_matrix_entry (hTh_c.sub hXi_c) i j)).mul
          (continuousOn_matrix_entry (hTh'_c.sub hXi'_c) i j)
    have hquad_c : ContinuousOn
        (fun s ↦ ⟪eu' s, P.toEuclideanLin (e_u s)⟫_ℝ + ⟪e_u s, P.toEuclideanLin (eu' s)⟫_ℝ)
        (Ici t₀) :=
      (heu'_c.inner
          (P.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn heu_c)).add
        (heu_c.inner (P.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn heu'_c))
    exact (hquad_c.add (continuousOn_const.mul (continuousOn_const.mul hsum1))).add
      (continuousOn_const.mul (continuousOn_const.mul hsum2))
  have hsum_int : ∑ k ∈ Finset.range N,
      ∫ τ in (t₁ + (k : ℝ) * T_pe)..(t₁ + ((k + 1 : ℕ) : ℝ) * T_pe), g τ ≤ V_max / c_min := by
    have hmono_blocks : ∀ k ∈ Finset.range N,
        c_min * ∫ τ in (t₁ + (k : ℝ) * T_pe)..(t₁ + ((k + 1 : ℕ) : ℝ) * T_pe), g τ ≤
          V (t₁ + (k : ℝ) * T_pe) - V (t₁ + ((k + 1 : ℕ) : ℝ) * T_pe) := fun k _ ↦ by
      set a_k : ℝ := t₁ + (k : ℝ) * T_pe; set b_k : ℝ := t₁ + ((k + 1 : ℕ) : ℝ) * T_pe
      have hab_k : a_k ≤ b_k := by dsimp only [a_k, b_k]; push_cast; nlinarith only [hT_pe]
      have ha_ge : t₁ ≤ a_k := by
        dsimp only [a_k]; nlinarith only [Nat.cast_nonneg (α := ℝ) k, hT_pe]
      have hsub_k : Icc a_k b_k ⊆ Ici t₀ := fun s hs ↦ ht₁.trans (ha_ge.trans hs.1)
      have hftc : ∫ τ in a_k..b_k, dV_exp τ = V b_k - V a_k :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hdV_exp s (hsub_k (uIcc_of_le hab_k ▸ hs)))
          ((hdV_exp_cont.mono hsub_k).intervalIntegrable_of_Icc hab_k)
      have hint_le : ∫ τ in a_k..b_k, (c_min * g τ) ≤ ∫ τ in a_k..b_k, (-dV_exp τ) :=
        intervalIntegral.integral_mono_on hab_k
          (((hg_cont.mono hsub_k).const_mul c_min).intervalIntegrable_of_Icc hab_k)
          ((hdV_exp_cont.mono hsub_k).neg.intervalIntegrable_of_Icc hab_k)
          fun s hs ↦ by linarith only [hdV_exp_le s (hsub_k hs)]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hftc] at hint_le
      linarith only [hint_le]
    have hsum_mono := Finset.sum_le_sum hmono_blocks
    rw [← Finset.mul_sum,
      show ∑ k ∈ Finset.range N, (V (t₁ + (k : ℝ) * T_pe) - V (t₁ + ((k + 1 : ℕ) : ℝ) * T_pe)) =
        V t₁ - V (t₁ + (N : ℝ) * T_pe) by
          simpa using Finset.sum_range_sub' (fun k : ℕ ↦ V (t₁ + (k : ℝ) * T_pe)) N] at hsum_mono
    rw [le_div_iff₀' hc_min_pos]; linarith only [hsum_mono, hVt1, hV_nonneg (t₁ + (N : ℝ) * T_pe)]
  by_contra hall; push Not at hall
  have hlt_sum : (N : ℝ) * (V_max / (c_min * (N : ℝ))) <
      ∑ k ∈ Finset.range N,
        ∫ τ in (t₁ + (k : ℝ) * T_pe)..(t₁ + ((k + 1 : ℕ) : ℝ) * T_pe), g τ := by
    rw [← show ∑ _ ∈ Finset.range N, (V_max / (c_min * (N : ℝ))) =
        (N : ℝ) * (V_max / (c_min * (N : ℝ))) by simp]
    exact Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩ fun k hk ↦ by
      have hk' := hall k hk
      rwa [show t₁ + ((k + 1 : ℕ) : ℝ) * T_pe = t₁ + (k : ℝ) * T_pe + T_pe by push_cast; ring]
  have hprod : (N : ℝ) * (V_max / (c_min * (N : ℝ))) = V_max / c_min := by
    field_simp [hN_pos.ne', hc_min_pos.ne']
  linarith only [hsum_int, hlt_sum, hprod]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ τ in a..b, ∑ i ∈ s, f i τ = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hadd := intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_apply] at hadd
    rw [hadd, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private structure HOTBlockConstants where
  (w_max c_lo C_hi V_max E_max L_φ' C_A C_B C_BP C_N C_eu B_e D_eu C_Xi B_diff : ℝ)
  (η r_e r_diff r_deu r_u r_th0 : ℝ)
  hw_max_pos : 0 < w_max
  hc_lo_pos : 0 < c_lo
  hC_hi_pos : 0 < C_hi
  hV_max_pos : 0 < V_max
  hE_max_pos : 0 < E_max
  hL_φ'_nonneg : 0 ≤ L_φ'
  hC_A_pos : 0 < C_A
  hC_B_pos : 0 < C_B
  hC_BP_pos : 0 < C_BP
  hC_N_nonneg : 0 ≤ C_N
  hB_e_pos : 0 < B_e
  hD_eu_pos : 0 < D_eu
  hB_diff_pos : 0 < B_diff
  hη_nonneg : 0 ≤ η
  hr_e_nonneg : 0 ≤ r_e
  hr_diff_nonneg : 0 ≤ r_diff

private lemma norm_toEuclideanLin_le_of_frob_sq_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hA : frobNormSq A ≤ C ^ 2) (hv : ‖v‖ ≤ B) : ‖A.toEuclideanLin v‖ ≤ C * B := by
  have hmul : frobNormSq A * ‖v‖ ^ 2 ≤ (C * B) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul hA (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _)
      (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' ((norm_toEuclideanLin_sq_le A v).trans hmul) (mul_nonneg hC hB)).2

private noncomputable def mkHOTBlockConstants {n_x n_u p : ℕ}
    (A_m P : Matrix (Fin n_x) (Fin n_x) ℝ) (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (mask : Fin n_u → Fin p → Bool) (w : Fin n_u → Fin p → ℝ)
    (w_min γ β μ c_e c_θ L_φ σ_min M_φ T_pe α p_min p_max ε₁ : ℝ) (N : ℕ) (hw_pos : 0 < w_min)
    (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 ≤ μ) (hce : 0 < c_e) (hcθ : 0 < c_θ)
    (hM_φ_pos : 0 < M_φ) (hT_pe : 0 < T_pe) (hp_min : 0 < p_min) (hp_max : 0 < p_max)
    (hε₁ : 0 < ε₁) (hN_ge : 1 ≤ N) : HOTBlockConstants :=
  let w_max : ℝ := wMax mask w; let c_lo : ℝ := min p_min (w_min / (3 * γ))
  let C_hi : ℝ := max p_max (3 * w_max / γ); let V_max : ℝ := C_hi * ε₁ ^ 2
  let E_max : ℝ := V_max / c_lo; let L_φ' : ℝ := max L_φ 0
  let C_A : ℝ := Real.sqrt (frobNormSq A_m) + 1; let C_B : ℝ := Real.sqrt (frobNormSq B_p) + 1
  let C_BP : ℝ := Real.sqrt (frobNormSq (B_pᵀ * P)) + 1; let C_N : ℝ := β * (1 + μ * M_φ ^ 2)
  let C_eu : ℝ := C_A * Real.sqrt E_max + C_B * (w_max * Real.sqrt E_max) * M_φ
  let B_e : ℝ := 2 * Real.sqrt E_max * C_eu + 1
  let D_eu : ℝ := C_A * C_eu +
    C_B * (w_max * C_N * Real.sqrt (2 * E_max) * M_φ + w_max * Real.sqrt E_max * L_φ') + 1
  let C_Xi : ℝ := γ * C_BP * Real.sqrt E_max * M_φ
  let B_diff : ℝ := 2 * E_max + 2 * (C_N ^ 2 * (2 * E_max) + C_Xi ^ 2) + 1
  let η : ℝ := V_max / (min c_e c_θ * (N : ℝ))
  let r_e : ℝ := η / T_pe + (2 * B_e + 1) * Real.sqrt (η / (B_e + 1))
  let r_diff : ℝ := η / T_pe + (2 * B_diff + 1) * Real.sqrt (η / (B_diff + 1))
  let r_deu : ℝ := 4 * Real.sqrt r_e / T_pe + (D_eu + 2) * Real.sqrt (Real.sqrt r_e)
  let r_u : ℝ := (r_deu + C_A * Real.sqrt r_e) / σ_min
  let r_th0 : ℝ :=
    (2 * T_pe / (α * w_min ^ 2)) * (r_u ^ 2 + (w_max * T_pe * C_N * M_φ) ^ 2 * r_diff)
  have hw_max_pos : 0 < w_max := wMax_pos mask w
  have hc_lo_pos : 0 < c_lo := lt_min hp_min (div_pos hw_pos (by positivity))
  have hC_hi_pos : 0 < C_hi := lt_max_of_lt_left hp_max
  have hV_max_pos : 0 < V_max := mul_pos hC_hi_pos (sq_pos_of_pos hε₁)
  have hE_max_pos : 0 < E_max := div_pos hV_max_pos hc_lo_pos
  have hL_φ'_nonneg : 0 ≤ L_φ' := le_max_right _ _
  have hC_A_pos : 0 < C_A := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  have hC_B_pos : 0 < C_B := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  have hC_BP_pos : 0 < C_BP := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  have hC_N_nonneg : 0 ≤ C_N := by positivity
  have hC_eu_nonneg : 0 ≤ C_eu := by positivity
  have hB_e_pos : 0 < B_e := by positivity
  have hD_eu_pos : 0 < D_eu := by positivity
  have hB_diff_pos : 0 < B_diff := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_nonneg : 0 ≤ η := div_nonneg hV_max_pos.le (mul_nonneg (lt_min hce hcθ).le hN_pos.le)
  have hr_e_nonneg : 0 ≤ r_e := add_nonneg (div_nonneg hη_nonneg hT_pe.le)
    (mul_nonneg (by linarith only [hB_e_pos]) (Real.sqrt_nonneg _))
  have hr_diff_nonneg : 0 ≤ r_diff := add_nonneg (div_nonneg hη_nonneg hT_pe.le)
    (mul_nonneg (by linarith only [hB_diff_pos]) (Real.sqrt_nonneg _))
  { w_max, c_lo, C_hi, V_max, E_max, L_φ', C_A, C_B, C_BP, C_N, C_eu, B_e, D_eu, C_Xi, B_diff,
    η, r_e, r_diff, r_deu, r_u, r_th0, hw_max_pos, hc_lo_pos, hC_hi_pos, hV_max_pos,
    hE_max_pos, hL_φ'_nonneg, hC_A_pos, hC_B_pos, hC_BP_pos, hC_N_nonneg, hB_e_pos, hD_eu_pos,
    hB_diff_pos, hη_nonneg, hr_e_nonneg, hr_diff_nonneg }

private lemma exists_block_pointwise_bounds {n_x n_u p : ℕ}
    {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {mask : Fin n_u → Fin p → Bool} {w : Fin n_u → Fin p → ℝ}
    {w_min γ β μ c_e c_θ t₀ L_φ σ_min : ℝ} {Φ_a Φ'_a : ℝ → EuclideanSpace ℝ (Fin p)}
    {M_φ T_pe α p_min p_max ε₁ : ℝ} {N : ℕ}
    (hw_pos : 0 < w_min) (hw_ge : ∀ i j, mask i j = true → w_min ≤ w i j)
    (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 ≤ μ) (hce : 0 < c_e) (hcθ : 0 < c_θ)
    (hM_φ_pos : 0 < M_φ) (hΦ_bound : ∀ t ≥ t₀, ‖Φ_a t‖ ≤ M_φ) (hT_pe : 0 < T_pe) (hα : 0 < α)
    (hquad : ∀ t ≥ t₀, ∀ ω : EuclideanSpace ℝ (Fin p),
      α * ‖ω‖ ^ 2 ≤ ∫ τ in t..(t + T_pe), ⟪Φ_a τ, ω⟫_ℝ ^ 2)
    (hΦ' : ∀ t ≥ t₀, HasDerivAt Φ_a (Φ'_a t) t ∧ ‖Φ'_a t‖ ≤ L_φ) (hσ_pos : 0 < σ_min)
    (hBp : ∀ v : EuclideanSpace ℝ (Fin n_u), σ_min * ‖v‖ ≤ ‖B_p.toEuclideanLin v‖)
    (hp_min : 0 < p_min) (hp_max : 0 < p_max)
    (hP_bounds : ∀ v : EuclideanSpace ℝ (Fin n_x),
      p_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq P v ∧
        Optimization.weightedNormSq P v ≤ p_max * ‖v‖ ^ 2)
    (hε₁ : 0 < ε₁) (hN_ge : 1 ≤ N)
    {e_u : ℝ → EuclideanSpace ℝ (Fin n_x)} {Ξ_a Θ_tilde : ℝ → Matrix (Fin n_u) (Fin p) ℝ}
    (hsys : IsHOTPESystem A_m P Q B_p mask w w_min γ β μ c_e c_θ t₀ Φ_a e_u Ξ_a Θ_tilde)
    {t₁ : ℝ} (ht₁ : t₀ ≤ t₁)
    (hinit : adaptiveErrorNormSq (e_u t₁) (Ξ_a t₁) (Θ_tilde t₁) ≤ ε₁ ^ 2) :
    let c := mkHOTBlockConstants A_m P B_p mask w w_min γ β μ c_e c_θ L_φ σ_min M_φ T_pe α
      p_min p_max ε₁ N hw_pos hγ hβ hμ hce hcθ hM_φ_pos hT_pe hp_min hp_max hε₁ hN_ge
    ∃ s_k ∈ Icc t₁ (t₁ + (N : ℝ) * T_pe),
      ‖e_u s_k‖ ^ 2 ≤ c.r_e ∧ frobNormSq (Θ_tilde s_k - Ξ_a s_k) ≤ c.r_diff ∧
        frobNormSq (Θ_tilde s_k) ≤ c.r_th0 := by
  intro c
  have hw_le : ∀ i j, mask i j = true → w i j ≤ c.w_max := fun _ _ hm ↦ le_wMax mask w hm
  set V : ℝ → ℝ := fun s ↦ blockHotLyapunov P w γ (e_u s) (Ξ_a s) (Θ_tilde s)
  have hV_nonneg : ∀ s, 0 ≤ V s := fun s ↦
    (mul_nonneg c.hc_lo_pos.le (by
      rw [adaptiveErrorNormSq_def]
      exact add_nonneg (add_nonneg (sq_nonneg _) (frobNormSq_nonneg _))
        (frobNormSq_nonneg _))).trans
      (hotLyapunov_lower mask hw_pos hγ (fun v ↦ (hP_bounds v).1) hw_ge _
        (hsys.mask_Ξ s) (hsys.mask_Θ s))
  have hV_le_max : ∀ s ≥ t₁, V s ≤ c.V_max := fun s hs ↦
    (hotLyapunov_antitone hsys (ht₁.trans le_rfl) (ht₁.trans hs) hs).trans
      ((hotLyapunov_upper mask c.hw_max_pos hγ (fun v ↦ (hP_bounds v).2) hw_le _
        (hsys.mask_Ξ t₁) (hsys.mask_Θ t₁)).trans (mul_le_mul_of_nonneg_left hinit c.hC_hi_pos.le))
  have hE_le_max : ∀ s ≥ t₁, adaptiveErrorNormSq (e_u s) (Ξ_a s) (Θ_tilde s) ≤ c.E_max :=
    fun s hs ↦ (le_div_iff₀' c.hc_lo_pos).mpr
      ((hotLyapunov_lower mask hw_pos hγ (fun v ↦ (hP_bounds v).1) hw_ge _
        (hsys.mask_Ξ s) (hsys.mask_Θ s)).trans (hV_le_max s hs))
  have heu_sq_max : ∀ s ≥ t₁, ‖e_u s‖ ^ 2 ≤ c.E_max := fun s hs ↦ by
    have h := hE_le_max s hs; rw [adaptiveErrorNormSq_def] at h
    linarith only [h, frobNormSq_nonneg (Ξ_a s), frobNormSq_nonneg (Θ_tilde s)]
  have heu_norm_max : ∀ s ≥ t₁, ‖e_u s‖ ≤ Real.sqrt c.E_max := fun s hs ↦ by
    nlinarith only [heu_sq_max s hs, norm_nonneg (e_u s), Real.sqrt_nonneg c.E_max,
      Real.sq_sqrt c.hE_max_pos.le]
  have hTh_sq_max : ∀ s ≥ t₁, frobNormSq (Θ_tilde s) ≤ c.E_max := fun s hs ↦ by
    have h := hE_le_max s hs; rw [adaptiveErrorNormSq_def] at h
    linarith only [h, sq_nonneg ‖e_u s‖, frobNormSq_nonneg (Ξ_a s)]
  have hdiff_sq_max : ∀ s ≥ t₁, frobNormSq (Θ_tilde s - Ξ_a s) ≤ 2 * c.E_max := fun s hs ↦ by
    have h := hE_le_max s hs; rw [adaptiveErrorNormSq_def] at h
    exact (frobNormSq_sub_le _ _).trans (by linarith only [h, sq_nonneg ‖e_u s‖])
  set eu' : ℝ → EuclideanSpace ℝ (Fin n_x) := fun s ↦
    A_m.toEuclideanLin (e_u s) +
      B_p.toEuclideanLin ((blockWeightMul w (Θ_tilde s)).toEuclideanLin (Φ_a s))
  set Xi' : ℝ → Matrix (Fin n_u) (Fin p) ℝ := fun s ↦
    blockMaskMul mask ((-γ) • outerVec ((B_pᵀ * P).toEuclideanLin (e_u s)) (Φ_a s))
  set Th' : ℝ → Matrix (Fin n_u) (Fin p) ℝ := fun s ↦
    (-β * (1 + μ * ‖Φ_a s‖ ^ 2)) • (Θ_tilde s - Ξ_a s)
  have hXi_deriv : ∀ s ≥ t₀, HasDerivAt Ξ_a (Xi' s) s := isHOTPESystem_hasDerivAt_Ξ_a hsys
  have hTh_deriv : ∀ s ≥ t₀, HasDerivAt Θ_tilde (Th' s) s := isHOTPESystem_hasDerivAt_Θ_tilde hsys
  have hdiff_deriv : ∀ s ≥ t₀, HasDerivAt (fun τ ↦ Θ_tilde τ - Ξ_a τ) (Th' s - Xi' s) s :=
    fun s hs ↦ hasDerivAt_matrix_sub (hTh_deriv s hs) (hXi_deriv s hs)
  have hW_Th_sq : ∀ s ≥ t₁, frobNormSq (blockWeightMul w (Θ_tilde s)) ≤
      (c.w_max * Real.sqrt c.E_max) ^ 2 := fun s hs ↦ by
    rw [mul_pow, Real.sq_sqrt c.hE_max_pos.le]
    exact (frobNormSq_blockWeightMul_le mask hw_pos hw_ge hw_le (hsys.mask_Θ s)).trans
      (mul_le_mul_of_nonneg_left (hTh_sq_max s hs) (sq_nonneg _))
  have heu'_bound : ∀ s ≥ t₁, ‖eu' s‖ ≤ c.C_eu := fun s hs ↦ by
    have h1 := (norm_toEuclideanLin_le_frob A_m (e_u s)).trans
      (mul_le_mul_of_nonneg_left (heu_norm_max s hs) c.hC_A_pos.le)
    have h2 := norm_toEuclideanLin_le_of_frob_sq_le
      (mul_nonneg c.hw_max_pos.le (Real.sqrt_nonneg _)) hM_φ_pos.le
      (hW_Th_sq s hs) (hΦ_bound s (ht₁.trans hs))
    have h3 : ‖B_p.toEuclideanLin ((blockWeightMul w (Θ_tilde s)).toEuclideanLin (Φ_a s))‖ ≤
        c.C_B * (c.w_max * Real.sqrt c.E_max) * M_φ := by
      calc _ ≤ c.C_B * ‖(blockWeightMul w (Θ_tilde s)).toEuclideanLin (Φ_a s)‖ :=
            norm_toEuclideanLin_le_frob B_p _
        _ ≤ c.C_B * (c.w_max * Real.sqrt c.E_max * M_φ) :=
          mul_le_mul_of_nonneg_left h2 c.hC_B_pos.le
        _ = c.C_B * (c.w_max * Real.sqrt c.E_max) * M_φ := by ring
    dsimp only [eu']; change _ ≤
      c.C_A * Real.sqrt c.E_max + c.C_B * (c.w_max * Real.sqrt c.E_max) * M_φ
    exact (norm_add_le _ _).trans (add_le_add h1 h3)
  have hTh'_sq_bound : ∀ s ≥ t₁,
      frobNormSq (Th' s) ≤ c.C_N ^ 2 * frobNormSq (Θ_tilde s - Ξ_a s) := fun s hs ↦ by
    have hscale_nn : 0 ≤ β * (1 + μ * ‖Φ_a s‖ ^ 2) :=
      mul_nonneg hβ.le (add_nonneg zero_le_one (mul_nonneg hμ (sq_nonneg _)))
    have hscale_le : β * (1 + μ * ‖Φ_a s‖ ^ 2) ≤ c.C_N := by
      have hphi2 := pow_le_pow_left₀ (norm_nonneg _) (hΦ_bound s (ht₁.trans hs)) 2
      have hbm : 0 ≤ β * μ := mul_nonneg hβ.le hμ
      change β * (1 + μ * ‖Φ_a s‖ ^ 2) ≤ β * (1 + μ * M_φ ^ 2); nlinarith only [hphi2, hbm]
    dsimp only [Th']; rw [frobNormSq_smul,
      show (-β * (1 + μ * ‖Φ_a s‖ ^ 2)) ^ 2 = (β * (1 + μ * ‖Φ_a s‖ ^ 2)) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hscale_nn hscale_le 2) (frobNormSq_nonneg _)
  have hXi'_sq_bound : ∀ s ≥ t₁, frobNormSq (Xi' s) ≤ c.C_Xi ^ 2 := fun s hs ↦ by
    have h1 : ‖(B_pᵀ * P).toEuclideanLin (e_u s)‖ ≤ c.C_BP * Real.sqrt c.E_max :=
      (norm_toEuclideanLin_le_frob (B_pᵀ * P) (e_u s)).trans
        (mul_le_mul_of_nonneg_left (heu_norm_max s hs) c.hC_BP_pos.le)
    refine (frobNormSq_blockMaskMul_le mask _).trans ?_
    change frobNormSq ((-γ) • outerVec ((B_pᵀ * P).toEuclideanLin (e_u s)) (Φ_a s)) ≤
      (γ * c.C_BP * Real.sqrt c.E_max * M_φ) ^ 2
    rw [frobNormSq_smul, neg_sq, frobNormSq_outerVec]
    have h12 : γ * ‖(B_pᵀ * P).toEuclideanLin (e_u s)‖ ≤ γ * c.C_BP * Real.sqrt c.E_max := by
      nlinarith only [h1, hγ]
    have hnn1 : 0 ≤ γ * c.C_BP * Real.sqrt c.E_max :=
      mul_nonneg (mul_nonneg hγ.le c.hC_BP_pos.le) (Real.sqrt_nonneg _)
    have hsq := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg hγ.le (norm_nonneg _)) (norm_nonneg _))
      ((mul_le_mul_of_nonneg_right h12 (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hΦ_bound s (ht₁.trans hs)) hnn1)) 2
    linarith only [hsq, show (γ * ‖(B_pᵀ * P).toEuclideanLin (e_u s)‖ * ‖Φ_a s‖) ^ 2 =
      γ ^ 2 * (‖(B_pᵀ * P).toEuclideanLin (e_u s)‖ ^ 2 * ‖Φ_a s‖ ^ 2) by ring]
  set eu'' : ℝ → EuclideanSpace ℝ (Fin n_x) := fun s ↦
    A_m.toEuclideanLin (eu' s) +
      B_p.toEuclideanLin ((blockWeightMul w (Th' s)).toEuclideanLin (Φ_a s) +
        (blockWeightMul w (Θ_tilde s)).toEuclideanLin (Φ'_a s))
  have heu'_deriv : ∀ s ≥ t₀, HasDerivAt eu' (eu'' s) s := fun s hs ↦ by
    have hmatvec : HasDerivAt (fun τ ↦ (blockWeightMul w (Θ_tilde τ)).toEuclideanLin (Φ_a τ))
        ((blockWeightMul w (Th' s)).toEuclideanLin (Φ_a s) +
          (blockWeightMul w (Θ_tilde s)).toEuclideanLin (Φ'_a s)) s := by
      have hcoord : HasDerivAt
          (fun τ (i : Fin n_u) ↦ ∑ j : Fin p, (w i j * Θ_tilde τ i j) * (Φ_a τ).ofLp j)
          (fun i : Fin n_u ↦ ∑ j : Fin p, ((w i j * Th' s i j) * (Φ_a s).ofLp j +
            (w i j * Θ_tilde s i j) * (Φ'_a s).ofLp j)) s := by
        rw [hasDerivAt_pi]; intro i
        have hsum := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
          (((hasDerivAt_pi.mp (hasDerivAt_pi.mp (hTh_deriv s hs) i) j).const_mul (w i j)).mul
            ((EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt s (hΦ' s hs).1))
        convert hsum using 1
        · ext τ; simp [Finset.sum_apply]
        · exact Finset.sum_congr rfl fun j _ ↦ rfl
      let e_u_lin : (Fin n_u → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n_u) :=
        (WithLp.linearEquiv 2 ℝ (Fin n_u → ℝ)).symm.toLinearMap.toContinuousLinearMap
      rw [show (fun τ ↦ (blockWeightMul w (Θ_tilde τ)).toEuclideanLin (Φ_a τ)) =
          e_u_lin ∘ fun τ i ↦ ∑ j, (w i j * Θ_tilde τ i j) * (Φ_a τ).ofLp j from by
            ext τ; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
              blockWeightMul_apply]; rfl,
        show ((blockWeightMul w (Th' s)).toEuclideanLin (Φ_a s) +
            (blockWeightMul w (Θ_tilde s)).toEuclideanLin (Φ'_a s)) = e_u_lin (fun i ↦ ∑ j,
            ((w i j * Th' s i j) * (Φ_a s).ofLp j + (w i j * Θ_tilde s i j) * (Φ'_a s).ofLp j))
          from by
            apply WithLp.ofLp_injective; ext i
            rw [show ((blockWeightMul w (Th' s)).toEuclideanLin (Φ_a s) +
              (blockWeightMul w (Θ_tilde s)).toEuclideanLin (Φ'_a s)).ofLp i =
              ∑ j, (w i j * Th' s i j) * (Φ_a s).ofLp j +
                ∑ j, (w i j * Θ_tilde s i j) * (Φ'_a s).ofLp j by
              simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, blockWeightMul_apply],
              ← Finset.sum_add_distrib]; rfl]
      exact e_u_lin.hasFDerivAt.comp_hasDerivAt s hcoord
    exact (A_m.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hsys.hasDerivAt_e_u s hs)).add
      (B_p.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hmatvec)
  have heu''_bound : ∀ s ≥ t₁, ‖eu'' s‖ ≤ c.D_eu := fun s hs ↦ by
    have hs₀ : t₀ ≤ s := ht₁.trans hs
    have h1 : ‖A_m.toEuclideanLin (eu' s)‖ ≤ c.C_A * c.C_eu :=
      (norm_toEuclideanLin_le_frob A_m (eu' s)).trans
        (mul_le_mul_of_nonneg_left (heu'_bound s hs) c.hC_A_pos.le)
    have hTh'_norm : frobNormSq (blockWeightMul w (Th' s)) ≤
        (c.w_max * c.C_N * Real.sqrt (2 * c.E_max)) ^ 2 := by
      rw [show (c.w_max * c.C_N * Real.sqrt (2 * c.E_max)) ^ 2 =
        c.w_max ^ 2 * (c.C_N ^ 2 * (2 * c.E_max)) by
          rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two c.hE_max_pos.le)]; ring]
      exact (frobNormSq_blockWeightMul_le mask hw_pos hw_ge hw_le fun i j hm ↦ by
        simp [Th', hsys.mask_Θ s i j hm, hsys.mask_Ξ s i j hm]).trans
        (mul_le_mul_of_nonneg_left ((hTh'_sq_bound s hs).trans
          (mul_le_mul_of_nonneg_left (hdiff_sq_max s hs) (sq_nonneg _))) (sq_nonneg _))
    have hterm1 := norm_toEuclideanLin_le_of_frob_sq_le
      (mul_nonneg (mul_nonneg c.hw_max_pos.le c.hC_N_nonneg) (Real.sqrt_nonneg _)) hM_φ_pos.le
      hTh'_norm (hΦ_bound s hs₀)
    have hterm2 := norm_toEuclideanLin_le_of_frob_sq_le
      (mul_nonneg c.hw_max_pos.le (Real.sqrt_nonneg _)) c.hL_φ'_nonneg (hW_Th_sq s hs)
      ((hΦ' s hs₀).2.trans (le_max_left _ _))
    have h2 : ‖B_p.toEuclideanLin ((blockWeightMul w (Th' s)).toEuclideanLin (Φ_a s) +
        (blockWeightMul w (Θ_tilde s)).toEuclideanLin (Φ'_a s))‖ ≤
        c.C_B * (c.w_max * c.C_N * Real.sqrt (2 * c.E_max) * M_φ +
          c.w_max * Real.sqrt c.E_max * c.L_φ') :=
      (norm_toEuclideanLin_le_frob B_p _).trans
        (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hterm1 hterm2))
          c.hC_B_pos.le)
    have htri := norm_add_le (A_m.toEuclideanLin (eu' s))
      (B_p.toEuclideanLin ((blockWeightMul w (Th' s)).toEuclideanLin (Φ_a s) +
        (blockWeightMul w (Θ_tilde s)).toEuclideanLin (Φ'_a s)))
    dsimp only [eu'']; change _ ≤ c.C_A * c.C_eu +
      c.C_B * (c.w_max * c.C_N * Real.sqrt (2 * c.E_max) * M_φ +
        c.w_max * Real.sqrt c.E_max * c.L_φ') + 1
    linarith only [htri, h1, h2]
  obtain ⟨k, hk_mem, hk_int⟩ := exists_block_integral_le hsys hΦ' ht₁ hT_pe hV_nonneg
    (hV_le_max t₁ le_rfl) hN_ge
  set s_k : ℝ := t₁ + (k : ℝ) * T_pe
  have hs_k_ge : t₁ ≤ s_k := by
    dsimp only [s_k]; nlinarith only [Nat.cast_nonneg (α := ℝ) k, hT_pe]
  have hs_k_le : s_k + T_pe ≤ t₁ + (N : ℝ) * T_pe := by
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hk_mem)
    dsimp only [s_k]; push_cast at hk1 ⊢; nlinarith only [hk1, hT_pe]
  have hdiff_cont : ContinuousOn (fun s ↦ frobNormSq (Θ_tilde s - Ξ_a s)) (Ici t₀) := fun s hs ↦
    (hasDerivAt_frobNormSq (M' := fun τ ↦ Th' τ - Xi' τ)
      (hdiff_deriv s hs)).continuousAt.continuousWithinAt
  have heu_c : ContinuousOn e_u (Ici t₀) :=
    fun s hs ↦ (hsys.hasDerivAt_e_u s hs).continuousAt.continuousWithinAt
  have heu_cont : ContinuousOn (fun s ↦ ‖e_u s‖ ^ 2) (Ici t₀) := heu_c.norm.pow 2
  have hsub_sk : Icc s_k (s_k + T_pe) ⊆ Ici t₀ := fun s hs ↦ ht₁.trans (hs_k_ge.trans hs.1)
  have hT_le : s_k ≤ s_k + T_pe := by linarith only [hT_pe]
  have h_sum_int : IntervalIntegrable
      (fun s ↦ ‖e_u s‖ ^ 2 + frobNormSq (Θ_tilde s - Ξ_a s)) volume s_k (s_k + T_pe) :=
    ((heu_cont.add hdiff_cont).mono hsub_sk).intervalIntegrable_of_Icc hT_le
  have hint_eu : ∫ τ in s_k..(s_k + T_pe), ‖e_u τ‖ ^ 2 ≤ c.η :=
    (intervalIntegral.integral_mono_on hT_le
      ((heu_cont.mono hsub_sk).intervalIntegrable_of_Icc hT_le) h_sum_int
      fun s _ ↦ le_add_of_nonneg_right (frobNormSq_nonneg _)).trans hk_int
  have hint_diff : ∫ τ in s_k..(s_k + T_pe), frobNormSq (Θ_tilde τ - Ξ_a τ) ≤ c.η :=
    (intervalIntegral.integral_mono_on hT_le
      ((hdiff_cont.mono hsub_sk).intervalIntegrable_of_Icc hT_le) h_sum_int
      fun s _ ↦ le_add_of_nonneg_left (sq_nonneg _)).trans hk_int
  have hpt_eu_sq : ∀ τ ∈ Icc s_k (s_k + T_pe), ‖e_u τ‖ ^ 2 ≤ c.r_e := by
    refine pointwise_le_of_intervalIntegral_le (f' := fun τ ↦ 2 * ⟪e_u τ, eu' τ⟫_ℝ)
      hT_pe c.hB_e_pos.le c.hη_nonneg (fun _ _ ↦ sq_nonneg _) (fun τ hτ ↦ ?_) hint_eu
    have hτ₁ : t₁ ≤ τ := hs_k_ge.trans hτ.1
    have hd_eu : HasDerivAt (fun s ↦ ‖e_u s‖ ^ 2) (2 * ⟪e_u τ, eu' τ⟫_ℝ) τ := by
      have hi := (hsys.hasDerivAt_e_u τ (ht₁.trans hτ₁)).inner ℝ
        (hsys.hasDerivAt_e_u τ (ht₁.trans hτ₁))
      convert hi using 1
      · ext s; exact (real_inner_self_eq_norm_sq (e_u s)).symm
      · rw [real_inner_comm]; ring
    refine ⟨hd_eu, ?_⟩
    have habs : |2 * ⟪e_u τ, eu' τ⟫_ℝ| ≤ 2 * (‖e_u τ‖ * ‖eu' τ‖) := by
      rw [abs_mul, abs_of_pos zero_lt_two]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
    change _ ≤ 2 * Real.sqrt c.E_max * c.C_eu + 1
    nlinarith only [habs, heu_norm_max τ hτ₁, heu'_bound τ hτ₁, norm_nonneg (e_u τ),
      norm_nonneg (eu' τ)]
  have hpt_diff_sq : ∀ τ ∈ Icc s_k (s_k + T_pe), frobNormSq (Θ_tilde τ - Ξ_a τ) ≤ c.r_diff := by
    refine pointwise_le_of_intervalIntegral_le
      (f' := fun τ ↦ 2 * frobInner (Θ_tilde τ - Ξ_a τ) (Th' τ - Xi' τ))
      hT_pe c.hB_diff_pos.le c.hη_nonneg (fun _ _ ↦ frobNormSq_nonneg _) (fun τ hτ ↦ ?_) hint_diff
    have hτ₁ : t₁ ≤ τ := hs_k_ge.trans hτ.1
    refine ⟨hasDerivAt_frobNormSq (M' := fun s ↦ Th' s - Xi' s)
      (hdiff_deriv τ (ht₁.trans hτ₁)), ?_⟩
    have hTh'2 : frobNormSq (Th' τ) ≤ c.C_N ^ 2 * (2 * c.E_max) :=
      (hTh'_sq_bound τ hτ₁).trans (mul_le_mul_of_nonneg_left (hdiff_sq_max τ hτ₁) (sq_nonneg _))
    change _ ≤ 2 * c.E_max + 2 * (c.C_N ^ 2 * (2 * c.E_max) + c.C_Xi ^ 2) + 1
    linarith only [two_abs_frobInner_le (Θ_tilde τ - Ξ_a τ) (Th' τ - Xi' τ),
      frobNormSq_sub_le (Th' τ) (Xi' τ), hTh'2, hdiff_sq_max τ hτ₁, hXi'_sq_bound τ hτ₁]
  have hpt_eu' : ∀ τ ∈ Icc s_k (s_k + T_pe), ‖eu' τ‖ ≤ c.r_deu := by
    refine norm_deriv_le_of_norm_le_of_deriv_lipschitz (f := e_u) hT_pe c.hD_eu_pos.le c.hr_e_nonneg
      (fun τ hτ ↦ ?_) (fun s₁ hs₁ s₂ hs₂ ↦ ?_)
    · refine ⟨hsys.hasDerivAt_e_u τ (ht₁.trans (hs_k_ge.trans hτ.1)), ?_⟩
      have hsq : ‖e_u τ‖ ^ 2 ≤ (Real.sqrt c.r_e) ^ 2 :=
        (hpt_eu_sq τ hτ).trans_eq (Real.sq_sqrt c.hr_e_nonneg).symm
      exact (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _)).2
    · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc s_k (s_k + T_pe))
        (fun s hs ↦ (heu'_deriv s (ht₁.trans (hs_k_ge.trans hs.1))).hasDerivWithinAt)
        (fun s hs ↦ heu''_bound s (hs_k_ge.trans hs.1))
        (convex_Icc s_k (s_k + T_pe)) hs₁ hs₂
      rwa [Real.norm_eq_abs] at hmv
  have hpt_reg : ∀ τ ∈ Icc s_k (s_k + T_pe),
      ‖(blockWeightMul w (Θ_tilde τ)).toEuclideanLin (Φ_a τ)‖ ≤ c.r_u := fun τ hτ ↦ by
    set u_vec : EuclideanSpace ℝ (Fin n_u) := (blockWeightMul w (Θ_tilde τ)).toEuclideanLin (Φ_a τ)
    have hupper : ‖B_p.toEuclideanLin u_vec‖ ≤ c.r_deu + c.C_A * Real.sqrt c.r_e := by
      have hid : B_p.toEuclideanLin u_vec = eu' τ - A_m.toEuclideanLin (e_u τ) := by
        dsimp only [eu', u_vec]; abel
      have heu_n : ‖e_u τ‖ ≤ Real.sqrt c.r_e := by
        nlinarith only [hpt_eu_sq τ hτ, norm_nonneg (e_u τ), Real.sqrt_nonneg c.r_e,
          Real.sq_sqrt c.hr_e_nonneg]
      rw [hid]; exact (norm_sub_le _ _).trans (add_le_add (hpt_eu' τ hτ)
        ((norm_toEuclideanLin_le_frob A_m (e_u τ)).trans
          (mul_le_mul_of_nonneg_left heu_n c.hC_A_pos.le)))
    change _ ≤ (c.r_deu + c.C_A * Real.sqrt c.r_e) / σ_min
    rw [le_div_iff₀ hσ_pos, mul_comm]; exact (hBp u_vec).trans hupper
  have hTh_var : ∀ τ ∈ Icc s_k (s_k + T_pe),
      frobNormSq (Θ_tilde s_k - Θ_tilde τ) ≤ (T_pe * c.C_N) ^ 2 * c.r_diff := fun τ hτ ↦ by
    have hmv := frobNormSq_sub_le_of_hasDerivAt (M := Θ_tilde) (M' := Th') hτ.1
      (mul_nonneg c.hC_N_nonneg (Real.sqrt_nonneg _)) fun s hs ↦ by
        have hs_block : s ∈ Icc s_k (s_k + T_pe) := ⟨hs.1, hs.2.trans hτ.2⟩
        have hs₁ : t₁ ≤ s := hs_k_ge.trans hs_block.1
        refine ⟨hTh_deriv s (ht₁.trans hs₁), ?_⟩
        rw [mul_pow, Real.sq_sqrt c.hr_diff_nonneg]
        exact (hTh'_sq_bound s hs₁).trans
          (mul_le_mul_of_nonneg_left (hpt_diff_sq s hs_block) (sq_nonneg _))
    rw [show frobNormSq (Θ_tilde s_k - Θ_tilde τ) = frobNormSq (Θ_tilde τ - Θ_tilde s_k) from by
      simp only [frobNormSq_def, Matrix.sub_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    have h1 : (c.C_N * Real.sqrt c.r_diff * (τ - s_k)) ^ 2 ≤
        (c.C_N * Real.sqrt c.r_diff * T_pe) ^ 2 :=
      pow_le_pow_left₀
        (mul_nonneg (mul_nonneg c.hC_N_nonneg (Real.sqrt_nonneg _)) (sub_nonneg.mpr hτ.1))
        (mul_le_mul_of_nonneg_left (by linarith only [hτ.2])
          (mul_nonneg c.hC_N_nonneg (Real.sqrt_nonneg _))) 2
    rw [show (c.C_N * Real.sqrt c.r_diff * T_pe) ^ 2 = (T_pe * c.C_N) ^ 2 * c.r_diff by
      rw [mul_pow, mul_pow, Real.sq_sqrt c.hr_diff_nonneg]; ring] at h1
    linarith only [hmv, h1]
  have hTh_sk_sq : frobNormSq (Θ_tilde s_k) ≤ c.r_th0 := by
    set W_sk : Matrix (Fin n_u) (Fin p) ℝ := blockWeightMul w (Θ_tilde s_k)
    have hΦ_c : ContinuousOn Φ_a (Icc s_k (s_k + T_pe)) :=
      fun τ hτ ↦ (hΦ' τ (ht₁.trans (hs_k_ge.trans hτ.1))).1.continuousAt.continuousWithinAt
    have hpe_sum : α * frobNormSq W_sk ≤
        ∫ τ in s_k..(s_k + T_pe), ‖W_sk.toEuclideanLin (Φ_a τ)‖ ^ 2 := by
      rw [← sum_norm_matrixRow_sq, Finset.mul_sum]
      have hsum_row := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        hquad s_k (ht₁.trans hs_k_ge) (matrixRow W_sk i)
      rw [← intervalIntegral_finset_sum Finset.univ
        (f := fun i τ ↦ ⟪Φ_a τ, matrixRow W_sk i⟫_ℝ ^ 2) fun i _ ↦
          ((hΦ_c.inner continuousOn_const).pow 2).intervalIntegrable_of_Icc
            (by linarith only [hT_pe])] at hsum_row
      simpa only [sum_inner_matrixRow_sq] using hsum_row
    have hpt_sk : ∀ τ ∈ Icc s_k (s_k + T_pe),
        ‖W_sk.toEuclideanLin (Φ_a τ)‖ ^ 2 ≤
          2 * (c.r_u ^ 2 + (c.w_max * T_pe * c.C_N * M_φ) ^ 2 * c.r_diff) := fun τ hτ ↦ by
      have hτ₀ : t₀ ≤ τ := ht₁.trans (hs_k_ge.trans hτ.1)
      have htri : ‖W_sk.toEuclideanLin (Φ_a τ)‖ ^ 2 ≤
          2 * (‖(blockWeightMul w (Θ_tilde τ)).toEuclideanLin (Φ_a τ)‖ ^ 2 +
            ‖(blockWeightMul w (Θ_tilde s_k - Θ_tilde τ)).toEuclideanLin (Φ_a τ)‖ ^ 2) := by
        rw [show W_sk.toEuclideanLin (Φ_a τ) =
          (blockWeightMul w (Θ_tilde τ)).toEuclideanLin (Φ_a τ) +
            (blockWeightMul w (Θ_tilde s_k - Θ_tilde τ)).toEuclideanLin (Φ_a τ) by
              dsimp only [W_sk]; rw [blockWeightMul_sub]
              apply WithLp.ofLp_injective; ext i
              simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
        have hn := norm_add_le ((blockWeightMul w (Θ_tilde τ)).toEuclideanLin (Φ_a τ))
          ((blockWeightMul w (Θ_tilde s_k - Θ_tilde τ)).toEuclideanLin (Φ_a τ))
        nlinarith only [hn, norm_nonneg ((blockWeightMul w (Θ_tilde τ)).toEuclideanLin (Φ_a τ) +
          (blockWeightMul w (Θ_tilde s_k - Θ_tilde τ)).toEuclideanLin (Φ_a τ)),
          sq_nonneg (‖(blockWeightMul w (Θ_tilde τ)).toEuclideanLin (Φ_a τ)‖ -
            ‖(blockWeightMul w (Θ_tilde s_k - Θ_tilde τ)).toEuclideanLin (Φ_a τ)‖)]
      have ht1 := pow_le_pow_left₀ (norm_nonneg _) (hpt_reg τ hτ) 2
      have ht2 : ‖(blockWeightMul w (Θ_tilde s_k - Θ_tilde τ)).toEuclideanLin (Φ_a τ)‖ ^ 2 ≤
          (c.w_max * T_pe * c.C_N * M_φ) ^ 2 * c.r_diff := by
        have hW_var := (frobNormSq_blockWeightMul_le mask hw_pos hw_ge hw_le fun i j hm ↦ by
          simp [hsys.mask_Θ s_k i j hm, hsys.mask_Θ τ i j hm]).trans
          (mul_le_mul_of_nonneg_left (hTh_var τ hτ) (sq_nonneg _))
        have hmul := mul_le_mul hW_var (pow_le_pow_left₀ (norm_nonneg _) (hΦ_bound τ hτ₀) 2)
          (sq_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) c.hr_diff_nonneg))
        rw [show (c.w_max ^ 2 * ((T_pe * c.C_N) ^ 2 * c.r_diff)) * M_φ ^ 2 =
          (c.w_max * T_pe * c.C_N * M_φ) ^ 2 * c.r_diff by ring] at hmul
        exact (norm_toEuclideanLin_sq_le _ (Φ_a τ)).trans hmul
      linarith only [htri, ht1, ht2]
    have hint_sk : ∫ τ in s_k..(s_k + T_pe), ‖W_sk.toEuclideanLin (Φ_a τ)‖ ^ 2 ≤
        T_pe * (2 * (c.r_u ^ 2 + (c.w_max * T_pe * c.C_N * M_φ) ^ 2 * c.r_diff)) := by
      have hm := intervalIntegral.integral_mono_on (by linarith only [hT_pe])
        (((W_sk.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn
          hΦ_c).norm.pow 2).intervalIntegrable_of_Icc (by linarith only [hT_pe]))
        (intervalIntegrable_const (μ := volume)) hpt_sk
      rwa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hm
    have hlow_sk : α * w_min ^ 2 * frobNormSq (Θ_tilde s_k) ≤ α * frobNormSq W_sk := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (frobNormSq_blockWeightMul_ge mask hw_pos hw_ge (hsys.mask_Θ s_k)) hα.le
    have hdiv := (le_div_iff₀' (mul_pos hα (sq_pos_of_pos hw_pos))).mpr
      ((hlow_sk.trans hpe_sum).trans hint_sk)
    change _ ≤ (2 * T_pe / (α * w_min ^ 2)) *
      (c.r_u ^ 2 + (c.w_max * T_pe * c.C_N * M_φ) ^ 2 * c.r_diff)
    linarith only [hdiv, show
      (T_pe * (2 * (c.r_u ^ 2 + (c.w_max * T_pe * c.C_N * M_φ) ^ 2 * c.r_diff))) /
        (α * w_min ^ 2) =
      (2 * T_pe / (α * w_min ^ 2)) *
        (c.r_u ^ 2 + (c.w_max * T_pe * c.C_N * M_φ) ^ 2 * c.r_diff) by ring]
  have hs_mem : s_k ∈ Icc s_k (s_k + T_pe) := left_mem_Icc.mpr (by linarith only [hT_pe])
  exact ⟨s_k, ⟨hs_k_ge, by linarith only [hs_k_le, hT_pe]⟩,
    hpt_eu_sq s_k hs_mem, hpt_diff_sq s_k hs_mem, hTh_sk_sq⟩

/-- Finite-time Lyapunov contraction: given `ε₁ > 0` and `ρ > 0`, there exists a uniform horizon
`T > 0` such that any trajectory of `IsHOTPESystem` starting with `adaptiveErrorNormSq ≤ ε₁ ^ 2`
at `t₁ ≥ t₀` satisfies `blockHotLyapunov ≤ ρ` at some `t₂ ∈ [t₁, t₁ + T]`. -/
lemma exists_time_hotLyapunov_le {n_x n_u p : ℕ}
    {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {mask : Fin n_u → Fin p → Bool} {w : Fin n_u → Fin p → ℝ}
    {w_min γ β μ c_e c_θ t₀ L_φ σ_min : ℝ} {Φ_a Φ'_a : ℝ → EuclideanSpace ℝ (Fin p)}
    (hP : P.PosDef) (hw_pos : 0 < w_min) (hw_ge : ∀ i j, mask i j = true → w_min ≤ w i j)
    (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 ≤ μ) (hce : 0 < c_e) (hcθ : 0 < c_θ)
    (hpe : IsPersistentlyExciting t₀ Φ_a)
    (hΦ' : ∀ t ≥ t₀, HasDerivAt Φ_a (Φ'_a t) t ∧ ‖Φ'_a t‖ ≤ L_φ) (hσ_pos : 0 < σ_min)
    (hBp : ∀ v : EuclideanSpace ℝ (Fin n_u), σ_min * ‖v‖ ≤ ‖B_p.toEuclideanLin v‖)
    {ε₁ ρ : ℝ} (hε₁ : 0 < ε₁) (hρ : 0 < ρ) :
    ∃ T > 0, ∀ (e_u : ℝ → EuclideanSpace ℝ (Fin n_x))
        (Ξ_a Θ_tilde : ℝ → Matrix (Fin n_u) (Fin p) ℝ),
        IsHOTPESystem A_m P Q B_p mask w w_min γ β μ c_e c_θ t₀ Φ_a e_u Ξ_a Θ_tilde →
        ∀ t₁ ≥ t₀, adaptiveErrorNormSq (e_u t₁) (Ξ_a t₁) (Θ_tilde t₁) ≤ ε₁ ^ 2 →
        ∃ t₂ ∈ Icc t₁ (t₁ + T),
          blockHotLyapunov P w γ (e_u t₂) (Ξ_a t₂) (Θ_tilde t₂) ≤ ρ := by
  rw [isPersistentlyExciting_def] at hpe
  obtain ⟨M_φ, hM_φ_pos, hΦ_bound, T_pe, hT_pe, α, hα, hquad⟩ := hpe
  obtain ⟨p_min, hp_min, p_max, hp_max, hP_bounds⟩ := exists_pos_weightedNormSq_bounds hP
  set c0 : HOTBlockConstants :=
    mkHOTBlockConstants A_m P B_p mask w w_min γ β μ c_e c_θ L_φ σ_min M_φ T_pe α
      p_min p_max ε₁ 1 hw_pos hγ hβ hμ hce hcθ hM_φ_pos hT_pe hp_min hp_max hε₁ le_rfl
  let η_fn : ℕ → ℝ := fun N ↦ c0.V_max / (min c_e c_θ * (N : ℝ))
  let r_e : ℕ → ℝ := fun N ↦ η_fn N / T_pe + (2 * c0.B_e + 1) * Real.sqrt (η_fn N / (c0.B_e + 1))
  let r_diff : ℕ → ℝ := fun N ↦
    η_fn N / T_pe + (2 * c0.B_diff + 1) * Real.sqrt (η_fn N / (c0.B_diff + 1))
  let r_deu : ℕ → ℝ := fun N ↦
    4 * Real.sqrt (r_e N) / T_pe + (c0.D_eu + 2) * Real.sqrt (Real.sqrt (r_e N))
  let r_u : ℕ → ℝ := fun N ↦ (r_deu N + c0.C_A * Real.sqrt (r_e N)) / σ_min
  let r_th0 : ℕ → ℝ := fun N ↦
    (2 * T_pe / (α * w_min ^ 2)) * (r_u N ^ 2 + (c0.w_max * T_pe * c0.C_N * M_φ) ^ 2 * r_diff N)
  let V_est : ℕ → ℝ := fun N ↦
    p_max * r_e N + (3 * c0.w_max / γ) * r_diff N + (2 * c0.w_max / γ) * r_th0 N
  have h_tendsto : Tendsto V_est atTop (𝓝 0) := by
    have h_eta : Tendsto η_fn atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (lt_min hce hcθ) tendsto_natCast_atTop_atTop)
    have h_re : Tendsto r_e atTop (𝓝 0) := by simpa [r_e] using ((h_eta.div_const T_pe).add
        (tendsto_const_nhds.mul (h_eta.div_const (c0.B_e + 1)).sqrt))
    have h_rdiff : Tendsto r_diff atTop (𝓝 0) := by simpa [r_diff] using ((h_eta.div_const T_pe).add
        (tendsto_const_nhds.mul (h_eta.div_const (c0.B_diff + 1)).sqrt))
    have h_rdeu : Tendsto r_deu atTop (𝓝 0) := by
      simpa [r_deu] using ((tendsto_const_nhds.mul h_re.sqrt).div_const T_pe).add
        (tendsto_const_nhds.mul h_re.sqrt.sqrt)
    have h_ru : Tendsto r_u atTop (𝓝 0) := by
      simpa [r_u] using (h_rdeu.add (tendsto_const_nhds.mul h_re.sqrt)).div_const σ_min
    have h_rth0 : Tendsto r_th0 atTop (𝓝 0) := by simpa [r_th0] using
        (tendsto_const_nhds.mul ((h_ru.pow 2).add (tendsto_const_nhds.mul h_rdiff)))
    simpa [V_est] using ((tendsto_const_nhds.mul h_re).add (tendsto_const_nhds.mul h_rdiff)).add
      (tendsto_const_nhds.mul h_rth0)
  obtain ⟨N, hN_ge, hN_le⟩ :=
    ((eventually_ge_atTop 1).and ((tendsto_order.1 h_tendsto).2 ρ hρ |>.mono fun _ h ↦ h.le)).exists
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨(N : ℝ) * T_pe, mul_pos hN_pos hT_pe, fun e_u Ξ_a Θ_tilde hsys t₁ ht₁ hinit ↦ ?_⟩
  obtain ⟨s_k, hs_k_mem, h_eu_s, h_df_s, hTh_sk_sq⟩ := exists_block_pointwise_bounds
    hw_pos hw_ge hγ hβ hμ hce hcθ hM_φ_pos hΦ_bound hT_pe hα hquad hΦ'
    hσ_pos hBp hp_min hp_max hP_bounds hε₁ hN_ge hsys ht₁ hinit
  refine ⟨s_k, hs_k_mem, ?_⟩
  set cN : HOTBlockConstants :=
    mkHOTBlockConstants A_m P B_p mask w w_min γ β μ c_e c_θ L_φ σ_min M_φ T_pe α
      p_min p_max ε₁ N hw_pos hγ hβ hμ hce hcθ hM_φ_pos hT_pe hp_min hp_max hε₁ hN_ge
  have hr_e_eq : cN.r_e = r_e N := rfl
  have hr_diff_eq : cN.r_diff = r_diff N := rfl
  have hr_th0_eq : cN.r_th0 = r_th0 N := rfl
  rw [hr_e_eq] at h_eu_s
  rw [hr_diff_eq] at h_df_s
  rw [hr_th0_eq] at hTh_sk_sq
  have hw_le : ∀ i j, mask i j = true → w i j ≤ c0.w_max := fun _ _ hm ↦ le_wMax mask w hm
  have hxi_sq : frobNormSq (Ξ_a s_k) ≤
      2 * (frobNormSq (Θ_tilde s_k) + frobNormSq (Θ_tilde s_k - Ξ_a s_k)) := by
    have hsub := frobNormSq_sub_le (Θ_tilde s_k) (Θ_tilde s_k - Ξ_a s_k)
    rwa [sub_sub_cancel] at hsub
  have h2 := (blockFrobSq_masked_le mask hw_le (hsys.mask_Ξ s_k)).trans
    (mul_le_mul_of_nonneg_left hxi_sq c0.hw_max_pos.le)
  have hdiff_mask : ∀ i j, mask i j = false → (Θ_tilde s_k - Ξ_a s_k) i j = 0 :=
    fun i j hm ↦ by simp [hsys.mask_Θ s_k i j hm, hsys.mask_Ξ s_k i j hm]
  have h3 := blockFrobSq_masked_le mask hw_le hdiff_mask
  have hd2 : blockFrobSq w (Ξ_a s_k) / γ ≤
      (2 * c0.w_max / γ) * (frobNormSq (Θ_tilde s_k) + frobNormSq (Θ_tilde s_k - Ξ_a s_k)) :=
    (div_le_div_of_nonneg_right h2 hγ.le).trans_eq (by ring)
  have hd3 : blockFrobSq w (Θ_tilde s_k - Ξ_a s_k) / γ ≤
      (c0.w_max / γ) * frobNormSq (Θ_tilde s_k - Ξ_a s_k) :=
    (div_le_div_of_nonneg_right h3 hγ.le).trans_eq (by ring)
  have hV_sk : blockHotLyapunov P w γ (e_u s_k) (Ξ_a s_k) (Θ_tilde s_k) ≤ V_est N := by
    calc blockHotLyapunov P w γ (e_u s_k) (Ξ_a s_k) (Θ_tilde s_k)
        ≤ p_max * ‖e_u s_k‖ ^ 2 + (2 * c0.w_max / γ) *
            (frobNormSq (Θ_tilde s_k) + frobNormSq (Θ_tilde s_k - Ξ_a s_k)) +
            (c0.w_max / γ) * frobNormSq (Θ_tilde s_k - Ξ_a s_k) := by
          simp only [blockHotLyapunov_def, one_div_mul_eq_div]
          linarith only [(hP_bounds (e_u s_k)).2, hd2, hd3]
      _ ≤ p_max * r_e N + (2 * c0.w_max / γ) * (r_th0 N + r_diff N) +
            (c0.w_max / γ) * r_diff N := by
          have h1 := mul_le_mul_of_nonneg_left h_eu_s hp_max.le
          have h2' := mul_le_mul_of_nonneg_left (add_le_add hTh_sk_sq h_df_s)
            (div_nonneg (mul_nonneg zero_le_two c0.hw_max_pos.le) hγ.le)
          have h3' := mul_le_mul_of_nonneg_left h_df_s (div_nonneg c0.hw_max_pos.le hγ.le)
          linarith only [h1, h2', h3']
      _ = V_est N := by dsimp only [V_est]; ring
  exact hV_sk.trans hN_le

end Papers.arxiv_2303_06221
