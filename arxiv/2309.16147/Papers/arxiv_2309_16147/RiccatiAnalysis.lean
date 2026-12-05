module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilian Bulgariu, Ionel-Dumitrel Ghiba,
   Hassam Khan, Patrizio Neff, "Rayleigh waves in isotropic elastic materials with micro-voids",
   arXiv:2309.16147 (v1), https://arxiv.org/abs/2309.16147. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SurfaceImpedanceVelocity

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Section 5: Riccati-Type Algebraic Analysis and Fu–Mielke Theorems

This module formalizes Section 5 (`waves-voids.tex:661–730`) of `arXiv:2309.16147v1` under
standard Lean axioms:

1. **Matrix limiting speed (`\label{deflim}`, `\eqref{x90}`)**: `IsMatrixLimitingSpeed`,
   equivalence with uniform positive definiteness of the rotated Stroh tensors
   `strohFamilyT_posDef_of_isMatrixLimitingSpeed` and
   `strohFamilyQ_posDef_of_isMatrixLimitingSpeed`, and the maximal-limiting-speed converse
   `isMatrixLimitingSpeed_of_real_roots_ge`.
2. **Fu–Mielke Theorem 5.2**:
   - Item 1 (`\eqref{13}`): `fuMielke_item1_quad_and_decay` and `surfaceDecayMatrix_exp_decay`
     (quadratic matrix equation, open right half-plane spectrum, uniqueness, Hermitian impedance
     `M = -(-X E + i Zᵀ)`, and exponential decay of `NormedSpace.exp (-(k x₂) E)`).
   - Item 2 (`\eqref{120}`, `\eqref{fmv}`, `\eqref{RTQ}`, `\eqref{21}`):
     `strohRotated_periodicity_and_quarter_turn` and `fuMielke_item2_riccati_and_integral`
     (repaired algebraic Riccati equation, uniqueness, explicit Barnett–Lothe integral formula,
     and periodicity/quarter-turn identities).
   - Item 3a–d: `fuMielke_item3_properties` (Hermiticity, zero derivative at `v = 0` and negative
     definiteness of `dM_v/dv` for `k ≠ 0` and `0 < v < vhat`, strict Loewner decrease, trace
     nonnegativity and positive real quadratic form, positive-definite real part, and repaired
     `M_v.PosDef ↔ 0 < M_v.det.re`).
   - Item 4 (repaired): `fuMielke_item4_secular_unique` and `fuMielke_item4_secular_iff`.
3. **Counterexamples to unguarded claims in Theorem 5.2**:
   - `fuMielke_item3b_zero_counterexample` (`v = 0` gives `deriv M_v 0 = 0`, not negative
     definite).
   - `fuMielke_item3d_and_item4_pos_no_root_counterexample` (`X = Y = 1, Z = 0, k = vhat = 1`
     has `M_v ≻ 0` and no secular root on `[0, 1)`, while
     `surfaceImpedanceMatrix_secular_fin3_witness` has `det M_v = 0` at `v = √3 / 2 ∈ (0, 1)`).
   - `fuMielke_item4_neg_static_det_counterexample` (`X = Y = 1` with skew
     `Z_{01} = 2, Z_{10} = -2` has `det M_0 = -3 < 0`, `¬ M_0.PosDef`, and no subsonic root on
     `[0, 1)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16147

open Matrix
open scoped ComplexOrder Matrix

private lemma map_ofReal_mul3 (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_one3 : (1 : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma map_ofReal_smul3 (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (r • A).map Complex.ofReal = r • A.map Complex.ofReal := by
  ext i j; simp [Complex.real_smul]

/-! ### Definition 5.1: Matrix Limiting Speed and Rotated Stroh Positivity -/

/-- Limiting speed `v̂ > 0` for real `3 × 3` matrices `(X, Y, Z)` at wave number `k`: for every
subsonic speed `v ∈ [0, v̂)`, the quadratic matrix pencil
`r² X + r (Z + Zᵀ) + (Y - k² v² 1)` has no real roots `r ∈ ℝ`. -/
def IsMatrixLimitingSpeed (X Y Z : Matrix (Fin 3) (Fin 3) ℝ) (k vhat : ℝ) : Prop :=
  0 < vhat ∧ ∀ v ∈ Set.Ico 0 vhat, ∀ r : ℝ,
    ((r ^ 2) • X + r • (Z + Zᵀ) + (Y - (k ^ 2 * v ^ 2) • 1)).det ≠ 0

theorem isMatrixLimitingSpeed_def (X Y Z : Matrix (Fin 3) (Fin 3) ℝ) (k vhat : ℝ) :
    IsMatrixLimitingSpeed X Y Z k vhat ↔
      0 < vhat ∧ ∀ v ∈ Set.Ico 0 vhat, ∀ r : ℝ,
        ((r ^ 2) • X + r • (Z + Zᵀ) + (Y - (k ^ 2 * v ^ 2) • 1)).det ≠ 0 := by rfl

@[simp]
theorem isMatrixLimitingSpeed_iff (X Y Z : Matrix (Fin 3) (Fin 3) ℝ) (k vhat : ℝ) :
    IsMatrixLimitingSpeed X Y Z k vhat ↔
      0 < vhat ∧ ∀ v ∈ Set.Ico 0 vhat, ∀ r : ℝ,
        ((r ^ 2) • X + r • (Z + Zᵀ) + (Y - (k ^ 2 * v ^ 2) • 1)).det ≠ 0 := by rfl

/-- When `X` is positive definite, `Y` is symmetric, and `vhat` is a matrix limiting speed for
`(X, Y, Z)` at wave number `k`, the rotated Stroh tensor
`strohFamilyT X (Y - k² v² 1) Z θ` is positive definite for every subsonic `v ∈ [0, vhat)` and
every `θ ∈ ℝ`. -/
theorem strohFamilyT_posDef_of_isMatrixLimitingSpeed
    {X Y Z : Matrix (Fin 3) (Fin 3) ℝ} {k vhat : ℝ}
    (hX : X.PosDef) (hY : Y.IsSymm) (hvhat : IsMatrixLimitingSpeed X Y Z k vhat) :
    ∀ v ∈ Set.Ico 0 vhat, ∀ θ : ℝ,
      (Matrix.strohFamilyT X (Y - (k ^ 2 * v ^ 2) • 1) Z θ).PosDef := by
  intro v hv
  have hYv : (Y - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).IsSymm :=
    hY.sub (Matrix.isSymm_one.smul _)
  exact (Matrix.strohFamilyT_posDef_iff_det_pencil_ne_zero hX hYv).mpr (hvhat.2 v hv)

/-- Dual rotated Stroh tensor `strohFamilyQ X (Y - k² v² 1) Z θ` is positive definite for all
subsonic `v ∈ [0, vhat)` and all `θ ∈ ℝ`. -/
theorem strohFamilyQ_posDef_of_isMatrixLimitingSpeed
    {X Y Z : Matrix (Fin 3) (Fin 3) ℝ} {k vhat : ℝ}
    (hX : X.PosDef) (hY : Y.IsSymm) (hvhat : IsMatrixLimitingSpeed X Y Z k vhat) :
    ∀ v ∈ Set.Ico 0 vhat, ∀ θ : ℝ,
      (Matrix.strohFamilyQ X (Y - (k ^ 2 * v ^ 2) • 1) Z θ).PosDef := by
  intro v hv θ
  rw [← Matrix.strohFamilyT_add_pi_div_two]
  exact strohFamilyT_posDef_of_isMatrixLimitingSpeed hX hY hvhat v hv (θ + Real.pi / 2)

/-- Maximal-limiting-speed converse: if `0 < vhat` and every `(v ≥ 0, r : ℝ)` solving the real
characteristic pencil equation `det(r² X + r (Z + Zᵀ) + Y - k² v² 1) = 0` satisfies `vhat ≤ v`,
then `vhat` is a matrix limiting speed. -/
theorem isMatrixLimitingSpeed_of_real_roots_ge (X Y Z : Matrix (Fin 3) (Fin 3) ℝ) (k vhat : ℝ)
    (hvhat : 0 < vhat)
    (hge : ∀ v : ℝ, 0 ≤ v → ∀ r : ℝ,
      ((r ^ 2) • X + r • (Z + Zᵀ) + (Y - (k ^ 2 * v ^ 2) • 1)).det = 0 → vhat ≤ v) :
    IsMatrixLimitingSpeed X Y Z k vhat := by
  refine ⟨hvhat, fun v hv r hr ↦ ?_⟩
  exact absurd (hge v hv.1 r hr) (not_le_of_gt hv.2)

/-! ### Hurwitz Exponential Decay for `Matrix.surfaceDecayMatrix` -/

private lemma exists_norm_exp_smul_le_of_spectrum_re_pos
    {E : Matrix (Fin 3) (Fin 3) ℂ} (hSpec : ∀ μ ∈ spectrum ℂ E, 0 < μ.re) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      (∀ y₀ : Fin 3 → ℂ,
        ‖NormedSpace.exp ((t : ℂ) • (-E)) *ᵥ y₀‖ ≤ K * Real.exp (-α * t) * ‖y₀‖) ∧
      (∀ i j : Fin 3, ‖(NormedSpace.exp ((t : ℂ) • (-E))) i j‖ ≤ K * Real.exp (-α * t)) := by
  let T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (-E)
  let q : Polynomial ℂ := (-E).charpoly
  have hq : Polynomial.aeval T q = 0 := by
    have hEq := Polynomial.aeval_algHom_apply
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)).toAlgEquiv.toAlgHom (-E) q
    change Polynomial.aeval T q = Matrix.toEuclideanCLM (𝕜 := ℂ) (Polynomial.aeval (-E) q) at hEq
    rw [hEq, Matrix.aeval_self_charpoly, map_zero]
  have hroots : ∀ z : ℂ, q.eval z = 0 → z.re < 0 := by
    intro z hz
    have hdet : (Matrix.scalar (Fin 3) z - (-E)).det = 0 := by
      simpa [q, Matrix.eval_charpoly] using hz
    have hnotUnit : ¬ IsUnit (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) z - (-E)) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
      simpa [Matrix.scalar_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal]
        using hdet
    have hnotUnitNeg : ¬ IsUnit (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) (-z) - E) := by
      intro hu
      have heq : algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) z - (-E) =
          -(algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) (-z) - E) := by
        rw [map_neg]; abel
      exact hnotUnit (heq ▸ hu.neg)
    have hpos : 0 < (-z).re := hSpec (-z) (spectrum.mem_iff.mpr hnotUnitNeg)
    simpa [Complex.neg_re] using hpos
  obtain ⟨K₀, α, hK₀, hα, hdecay⟩ :=
    ContinuousLinearMap.exists_norm_exp_smul_le_of_aeval_eq_zero' T hq hroots
  have hExp : ∀ t : ℝ,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • (-E))) =
        NormedSpace.exp ((t : ℂ) • T) := by
    intro t
    let f := (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)).symm
    have hsum : HasSum (fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ • ((t : ℂ) • T) ^ n)
        (NormedSpace.exp ((t : ℂ) • T)) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • T)
    have hfsum : HasSum (fun n : ℕ ↦ f ((Nat.factorial n : ℂ)⁻¹ • ((t : ℂ) • T) ^ n))
        (f (NormedSpace.exp ((t : ℂ) • T))) :=
      hsum.map f Matrix.continuous_toEuclideanCLM_symm
    have hsmul : ∀ (c : ℂ) (x : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)),
        f (c • x) = c • f x := fun c x ↦ map_smul f.toAlgEquiv.toLinearMap c x
    have hterm : (fun n : ℕ ↦ f ((Nat.factorial n : ℂ)⁻¹ • ((t : ℂ) • T) ^ n)) =
        fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ • ((t : ℂ) • (-E)) ^ n := by
      ext n i j
      have hfT : f ((t : ℂ) • T) = (t : ℂ) • (-E) := by
        rw [hsmul]
        dsimp [f, T]
        rw [StarAlgEquiv.symm_apply_apply]
      have hfq : f ((Nat.factorial n : ℂ)⁻¹ • ((t : ℂ) • T) ^ n) =
          (Nat.factorial n : ℂ)⁻¹ • ((t : ℂ) • (-E)) ^ n := by
        rw [hsmul, map_pow, hfT]
      exact congr_fun (congr_fun hfq i) j
    rw [hterm] at hfsum
    have hexp_eq : NormedSpace.exp ((t : ℂ) • (-E)) = f (NormedSpace.exp ((t : ℂ) • T)) := by
      rw [NormedSpace.exp_eq_tsum ℂ]
      dsimp only
      rw [hfsum.tsum_eq]
    rw [hexp_eq]
    exact (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply _
  refine ⟨3 * K₀, α, by positivity, hα, fun t ht ↦ ?_⟩
  have hCLM : ‖NormedSpace.exp ((t : ℂ) • T)‖ ≤ K₀ * Real.exp (-α * t) := hdecay t ht
  constructor
  · intro y₀
    let x₀ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 y₀
    have hx₀_le : ‖x₀‖ ≤ 3 * ‖y₀‖ := by
      have hsq : ‖x₀‖ ^ 2 ≤ (3 * ‖y₀‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum : ∑ i : Fin 3, ‖x₀ i‖ ^ 2 ≤ 3 * ‖y₀‖ ^ 2 := by
          calc ∑ i : Fin 3, ‖x₀ i‖ ^ 2
              ≤ ∑ _i : Fin 3, ‖y₀‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hle : ‖y₀ i‖ ≤ ‖y₀‖ := norm_le_pi_norm y₀ i
                exact sq_le_sq' (by linarith [norm_nonneg (y₀ i), norm_nonneg y₀]) hle
            _ = 3 * ‖y₀‖ ^ 2 := by simp
        nlinarith [sq_nonneg ‖y₀‖]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hy_norm : ‖NormedSpace.exp ((t : ℂ) • (-E)) *ᵥ y₀‖ ≤
        ‖NormedSpace.exp ((t : ℂ) • T) x₀‖ := by
      rw [← hExp t, Matrix.toEuclideanCLM_toLp]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
      exact PiLp.norm_apply_le (WithLp.toLp 2 (NormedSpace.exp ((t : ℂ) • (-E)) *ᵥ y₀)) i
    calc ‖NormedSpace.exp ((t : ℂ) • (-E)) *ᵥ y₀‖
        ≤ ‖NormedSpace.exp ((t : ℂ) • T) x₀‖ := hy_norm
      _ ≤ ‖NormedSpace.exp ((t : ℂ) • T)‖ * ‖x₀‖ := (NormedSpace.exp ((t : ℂ) • T)).le_opNorm x₀
      _ ≤ (K₀ * Real.exp (-α * t)) * (3 * ‖y₀‖) := by
          gcongr
      _ = (3 * K₀) * Real.exp (-α * t) * ‖y₀‖ := by ring
  · intro i j
    let e_j : Fin 3 → ℂ := Pi.single j (1 : ℂ)
    let x_j : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 e_j
    have hx_j : ‖x_j‖ = 1 := by
      have hsq : ‖x_j‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [x_j, e_j]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact (h (Finset.mem_univ j)).elim
      nlinarith [norm_nonneg x_j]
    have hij_le : ‖(NormedSpace.exp ((t : ℂ) • (-E))) i j‖ ≤
        ‖NormedSpace.exp ((t : ℂ) • T) x_j‖ := by
      have hmul : (NormedSpace.exp ((t : ℂ) • (-E)) *ᵥ e_j) i =
          (NormedSpace.exp ((t : ℂ) • (-E))) i j := by
        simp [e_j, Matrix.mulVec_single]
      rw [← hmul, ← hExp t, Matrix.toEuclideanCLM_toLp]
      exact PiLp.norm_apply_le (WithLp.toLp 2 (NormedSpace.exp ((t : ℂ) • (-E)) *ᵥ e_j)) i
    calc ‖(NormedSpace.exp ((t : ℂ) • (-E))) i j‖
        ≤ ‖NormedSpace.exp ((t : ℂ) • T) x_j‖ := hij_le
      _ ≤ ‖NormedSpace.exp ((t : ℂ) • T)‖ * ‖x_j‖ :=
          (NormedSpace.exp ((t : ℂ) • T)).le_opNorm x_j
      _ = ‖NormedSpace.exp ((t : ℂ) • T)‖ := by rw [hx_j, mul_one]
      _ ≤ K₀ * Real.exp (-α * t) := hCLM
      _ ≤ (3 * K₀) * Real.exp (-α * t) := by
          have hexp_pos : 0 ≤ Real.exp (-α * t) := (Real.exp_pos _).le
          nlinarith

/-- **Hurwitz Exponential Decay of `surfaceDecayMatrix`**: for `X, Y ≻ 0`, `0 < k`, and any
subsonic speed `v ∈ [0, vhat)` with `IsMatrixLimitingSpeed X Y Z k vhat`, the matrix exponential
`NormedSpace.exp (-(k * x₂) • E)` decays exponentially as `x₂ → ∞` both in operator action on
`Fin 3 → ℂ` and entrywise. -/
theorem surfaceDecayMatrix_exp_decay {X Y Z : Matrix (Fin 3) (Fin 3) ℝ} {k vhat v : ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) (hvhat : IsMatrixLimitingSpeed X Y Z k vhat)
    (hk : 0 < k) (hv : v ∈ Set.Ico 0 vhat) :
    let E := Matrix.surfaceDecayMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ x₂ : ℝ, 0 ≤ x₂ →
      (∀ y₀ : Fin 3 → ℂ,
        ‖NormedSpace.exp ((-(k * x₂) : ℂ) • E) *ᵥ y₀‖ ≤ K * Real.exp (-α * x₂) * ‖y₀‖) ∧
      (∀ i j : Fin 3,
        ‖(NormedSpace.exp ((-(k * x₂) : ℂ) • E)) i j‖ ≤ K * Real.exp (-α * x₂)) := by
  intro E
  have hT := strohFamilyT_posDef_of_isMatrixLimitingSpeed hX
    (isHermitian_iff_isSymm.mp hY.isHermitian) hvhat v hv
  have hSpec : ∀ μ ∈ spectrum ℂ E, 0 < μ.re :=
    fun μ hμ ↦ Matrix.surfaceDecayMatrix_spectrum_re_pos hT hμ
  obtain ⟨K, α₀, hK, hα₀, hbound⟩ := exists_norm_exp_smul_le_of_spectrum_re_pos hSpec
  refine ⟨K, α₀ * k, hK, mul_pos hα₀ hk, fun x₂ hx₂ ↦ ?_⟩
  have hkx₂ : 0 ≤ k * x₂ := mul_nonneg hk.le hx₂
  have hsmul : ((-(k * x₂) : ℂ) • E) = ((k * x₂ : ℝ) : ℂ) • (-E) := by
    simp [neg_smul, smul_neg]
  have hrate : -α₀ * (k * x₂) = -(α₀ * k) * x₂ := by ring
  simpa only [hsmul, hrate] using hbound (k * x₂) hkx₂

/-! ### Fu–Mielke Theorem 5.2: Items 1, 2, 3a–d, and 4 -/

/-- **Fu–Mielke Theorem 5.2, Item 1 (`\label{fmth}`, `\eqref{13}`)**: for `X, Y ≻ 0` and any
subsonic speed `v ∈ [0, vhat)`, `E = surfaceDecayMatrix X (Y - k² v² 1) Z` is the unique
solution to `X E² - i (Z + Zᵀ) E - (Y - k² v² 1) = 0` with `Re(spec(E)) > 0`, the impedance
matrix `M = -(-X E + i Zᵀ)` is Hermitian, and for `0 < k` the flow `exp(-(k x₂) E)` decays
exponentially for `x₂ ≥ 0`. -/
theorem fuMielke_item1_quad_and_decay {X Y Z : Matrix (Fin 3) (Fin 3) ℝ} {k vhat v : ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) (hvhat : IsMatrixLimitingSpeed X Y Z k vhat)
    (hv : v ∈ Set.Ico 0 vhat) :
    let E := Matrix.surfaceDecayMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z
    let M := Matrix.surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z
    (X.map Complex.ofReal * E ^ 2 -
        Complex.I • (Z + Zᵀ).map Complex.ofReal * E -
        (Y - (k ^ 2 * v ^ 2) • 1).map Complex.ofReal = 0) ∧
      (∀ μ ∈ spectrum ℂ E, 0 < μ.re) ∧
      (∀ E' : Matrix (Fin 3) (Fin 3) ℂ,
        X.map Complex.ofReal * E' ^ 2 -
          Complex.I • (Z + Zᵀ).map Complex.ofReal * E' -
          (Y - (k ^ 2 * v ^ 2) • 1).map Complex.ofReal = 0 →
        (∀ μ ∈ spectrum ℂ E', 0 < μ.re) → E' = E) ∧
      M = -(-X.map Complex.ofReal * E + Complex.I • (Zᵀ).map Complex.ofReal) ∧
      M.IsHermitian ∧
      (0 < k → ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ x₂ : ℝ, 0 ≤ x₂ →
        (∀ y₀ : Fin 3 → ℂ,
          ‖NormedSpace.exp ((-(k * x₂) : ℂ) • E) *ᵥ y₀‖ ≤ K * Real.exp (-α * x₂) * ‖y₀‖) ∧
        (∀ i j : Fin 3,
          ‖(NormedSpace.exp ((-(k * x₂) : ℂ) • E)) i j‖ ≤ K * Real.exp (-α * x₂))) := by
  intro E M
  have hT := strohFamilyT_posDef_of_isMatrixLimitingSpeed hX
    (isHermitian_iff_isSymm.mp hY.isHermitian) hvhat v hv
  have hXXinv : X.map Complex.ofReal * (X⁻¹).map Complex.ofReal = 1 := by
    rw [← map_ofReal_mul3, Matrix.mul_nonsing_inv X (isUnit_iff_isUnit_det X |>.mp hX.isUnit),
      map_ofReal_one3]
  have hM_eq : M = -(-X.map Complex.ofReal * E + Complex.I • (Zᵀ).map Complex.ofReal) := by
    have hXE : X.map Complex.ofReal * E = M + Complex.I • (Zᵀ).map Complex.ofReal := by
      dsimp [E, M]
      rw [Matrix.surfaceDecayMatrix_def, ← Matrix.mul_assoc, hXXinv, one_mul]
    rw [neg_mul, neg_add, neg_neg, hXE]
    abel
  refine ⟨Matrix.surfaceDecayMatrix_quad_eq hT,
    fun μ hμ ↦ Matrix.surfaceDecayMatrix_spectrum_re_pos hT hμ,
    fun E' hEq hSpec ↦ Matrix.surfaceDecayMatrix_unique hT hEq hSpec,
    hM_eq, Matrix.surfaceImpedanceMatrix_isHermitian hT,
    fun hk ↦ surfaceDecayMatrix_exp_decay hX hY hvhat hk hv⟩

/-- Periodicity and quarter-turn shift identities (`\eqref{RTQ}`, `\eqref{21}`) for the rotated
Stroh family `(T(θ), R(θ), Q(θ))` associated with `(X, Y - k² v² 1, Z)`. -/
theorem strohRotated_periodicity_and_quarter_turn {X Y Z : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm) (k v θ : ℝ) :
    let Y' := Y - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    Matrix.strohFamilyT X Y' Z (θ + Real.pi) = Matrix.strohFamilyT X Y' Z θ ∧
      Matrix.strohFamilyR X Y' Z (θ + Real.pi) = Matrix.strohFamilyR X Y' Z θ ∧
      Matrix.strohFamilyQ X Y' Z (θ + Real.pi) = Matrix.strohFamilyQ X Y' Z θ ∧
      Matrix.strohFamilyQ X Y' Z (θ + Real.pi / 2) = Matrix.strohFamilyT X Y' Z θ ∧
      Matrix.strohFamilyR X Y' Z (θ + Real.pi / 2) = -(Matrix.strohFamilyR X Y' Z θ)ᵀ ∧
      Matrix.strohFamilyT X Y' Z (θ + Real.pi / 2) = Matrix.strohFamilyQ X Y' Z θ := by
  intro Y'
  have hY' : Y'.IsSymm := hY.sub (Matrix.isSymm_one.smul _)
  exact ⟨Matrix.strohFamilyT_add_pi X Y' Z θ, Matrix.strohFamilyR_add_pi X Y' Z θ,
    Matrix.strohFamilyQ_add_pi X Y' Z θ, Matrix.strohFamilyQ_add_pi_div_two X Y' Z θ,
    Matrix.strohFamilyR_add_pi_div_two Z hX hY' θ, Matrix.strohFamilyT_add_pi_div_two X Y' Z θ⟩

/-- **Fu–Mielke Theorem 5.2, Item 2 (`\label{fmth}`, `\eqref{120}`, `\eqref{fmv}`, `\eqref{RTQ}`,
`\eqref{21}`)**: repaired algebraic Riccati equation `(M - i Z) X⁻¹ (M + i Zᵀ) - (Y - k² v² 1)
= 0`, uniqueness among stabilizing solutions (`Re(spec(X⁻¹ (M + i Zᵀ))) > 0`), explicit
Barnett–Lothe integral representation
`M = (∫₀^π T(θ)⁻¹ dθ)⁻¹ (π 1 - i ∫₀^π T(θ)⁻¹ R(θ)ᵀ dθ) = H⁻¹ + i H⁻¹ S`, and
periodicity/quarter-turn shift identities. -/
theorem fuMielke_item2_riccati_and_integral {X Y Z : Matrix (Fin 3) (Fin 3) ℝ} {k vhat v : ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) (hvhat : IsMatrixLimitingSpeed X Y Z k vhat)
    (hv : v ∈ Set.Ico 0 vhat) :
    let Y' := Y - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let M := Matrix.surfaceImpedanceMatrix X Y' Z
    let H := Matrix.fuMielkeH X Y' Z
    let S := Matrix.fuMielkeS X Y' Z
    ((M - Complex.I • Z.map Complex.ofReal) * (X⁻¹).map Complex.ofReal *
        (M + Complex.I • (Zᵀ).map Complex.ofReal) - Y'.map Complex.ofReal = 0) ∧
      (∀ μ ∈ spectrum ℂ ((X⁻¹).map Complex.ofReal * (M + Complex.I • (Zᵀ).map Complex.ofReal)),
        0 < μ.re) ∧
      (∀ M' : Matrix (Fin 3) (Fin 3) ℂ,
        (M' - Complex.I • Z.map Complex.ofReal) * (X⁻¹).map Complex.ofReal *
          (M' + Complex.I • (Zᵀ).map Complex.ofReal) - Y'.map Complex.ofReal = 0 →
        (∀ μ ∈ spectrum ℂ
            ((X⁻¹).map Complex.ofReal * (M' + Complex.I • (Zᵀ).map Complex.ofReal)),
          0 < μ.re) →
        M' = M) ∧
      M = (Matrix.of fun i j ↦
          ∫ θ in (0 : ℝ)..Real.pi, (Matrix.strohFamilyT X Y' Z θ)⁻¹ i j)⁻¹.map Complex.ofReal *
        (Real.pi • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Complex.I • (Matrix.of fun i j ↦
          ∫ θ in (0 : ℝ)..Real.pi,
            ((Matrix.strohFamilyT X Y' Z θ)⁻¹ * (Matrix.strohFamilyR X Y' Z θ)ᵀ) i j).map
            Complex.ofReal) ∧
      M = (H⁻¹).map Complex.ofReal + Complex.I • (H⁻¹ * S).map Complex.ofReal ∧
      (∀ θ : ℝ,
        Matrix.strohFamilyT X Y' Z (θ + Real.pi) = Matrix.strohFamilyT X Y' Z θ ∧
        Matrix.strohFamilyR X Y' Z (θ + Real.pi) = Matrix.strohFamilyR X Y' Z θ ∧
        Matrix.strohFamilyQ X Y' Z (θ + Real.pi) = Matrix.strohFamilyQ X Y' Z θ ∧
        Matrix.strohFamilyQ X Y' Z (θ + Real.pi / 2) = Matrix.strohFamilyT X Y' Z θ ∧
        Matrix.strohFamilyR X Y' Z (θ + Real.pi / 2) = -(Matrix.strohFamilyR X Y' Z θ)ᵀ ∧
        Matrix.strohFamilyT X Y' Z (θ + Real.pi / 2) = Matrix.strohFamilyQ X Y' Z θ) := by
  intro Y' M H S
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX.isHermitian
  have hY_symm : Y.IsSymm := isHermitian_iff_isSymm.mp hY.isHermitian
  have hT := strohFamilyT_posDef_of_isMatrixLimitingSpeed hX hY_symm hvhat v hv
  have hH_pd := Matrix.fuMielkeH_posDef hT
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ ∫ θ in (0 : ℝ)..Real.pi, (Matrix.strohFamilyT X Y' Z θ)⁻¹ i j
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    ∫ θ in (0 : ℝ)..Real.pi,
      ((Matrix.strohFamilyT X Y' Z θ)⁻¹ * (Matrix.strohFamilyR X Y' Z θ)ᵀ) i j
  have hHA : A = Real.pi • H := by
    ext i j
    simp [A, H, Matrix.fuMielkeH_apply]
  have hBS : B = (-Real.pi) • S := by
    ext i j
    simp [B, S, Matrix.fuMielkeS_apply]
  have hHHinv : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv H (isUnit_iff_isUnit_det H |>.mp hH_pd.isUnit)
  have hAinv : A⁻¹ = Real.pi⁻¹ • H⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hHA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hpi, one_smul, hHHinv]
  have hInt : M = A⁻¹.map Complex.ofReal *
      (Real.pi • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Complex.I • B.map Complex.ofReal) := by
    have h1 : (A⁻¹.map Complex.ofReal) * (Real.pi • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        (H⁻¹).map Complex.ofReal := by
      rw [hAinv, map_ofReal_smul3, smul_mul_assoc, mul_smul_comm, Matrix.mul_one, smul_smul,
        inv_mul_cancel₀ hpi, one_smul]
    have h2 : (A⁻¹.map Complex.ofReal) * (Complex.I • B.map Complex.ofReal) =
        -(Complex.I • (H⁻¹ * S).map Complex.ofReal) := by
      rw [hAinv, hBS, map_ofReal_smul3, map_ofReal_smul3, smul_mul_assoc, mul_smul_comm,
        mul_smul_comm, ← map_ofReal_mul3]
      ext i j
      simp [Complex.real_smul, mul_left_comm]
    rw [mul_sub, h1, h2, sub_neg_eq_add]
    dsimp only [M]
    rw [Matrix.surfaceImpedanceMatrix_def]
  refine ⟨Matrix.surfaceImpedanceMatrix_riccati hT, ?_,
    fun M' hRic hSpec ↦ Matrix.surfaceImpedanceMatrix_unique hT hRic hSpec,
    hInt, Matrix.surfaceImpedanceMatrix_def X Y' Z,
    fun θ ↦ strohRotated_periodicity_and_quarter_turn hX_symm hY_symm k v θ⟩
  intro μ hμ
  have hE : (X⁻¹).map Complex.ofReal * (M + Complex.I • (Zᵀ).map Complex.ofReal) =
      Matrix.surfaceDecayMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z :=
    (Matrix.surfaceDecayMatrix_def X Y' Z).symm
  rw [hE] at hμ
  exact Matrix.surfaceDecayMatrix_spectrum_re_pos hT hμ

/-- **Fu–Mielke Theorem 5.2, Item 3a–d**: for `X, Y ≻ 0` and subsonic speeds
`v ∈ [0, vhat)` with `IsMatrixLimitingSpeed X Y Z k vhat`:
- (3a) `M_v` is Hermitian;
- (3b) `deriv M_v 0 = 0`, while for `k ≠ 0` and `v ∈ (0, vhat)` we have `(-deriv M_v v).PosDef`
  and strict Loewner decrease `(M_{v₁} - M_{v₂}).PosDef` for `0 ≤ v₁ < v₂ < vhat`;
- (3c) `0 ≤ M_v.trace.re` and `0 ≤ (star (ofReal ∘ w) ⬝ᵥ M_v *ᵥ (ofReal ∘ w)).re` for all real
  `w : Fin 3 → ℝ` (strictly `> 0` for `w ≠ 0`);
- (3d, repaired) `(M_v.map Complex.re).PosDef` and `M_v.PosDef ↔ 0 < M_v.det.re`. -/
theorem fuMielke_item3_properties {X Y Z : Matrix (Fin 3) (Fin 3) ℝ} {k vhat : ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) (hvhat : IsMatrixLimitingSpeed X Y Z k vhat) :
    let M : ℝ → Matrix (Fin 3) (Fin 3) ℂ :=
      fun v ↦ Matrix.surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z
    (∀ v ∈ Set.Ico 0 vhat, (M v).IsHermitian) ∧
      (deriv M 0 = 0 ∧
        (k ≠ 0 → ∀ v ∈ Set.Ioo 0 vhat, (-deriv M v).PosDef) ∧
        (k ≠ 0 → ∀ ⦃v₁ v₂⦄, v₁ ∈ Set.Ico 0 vhat → v₂ ∈ Set.Ico 0 vhat → v₁ < v₂ →
          (M v₁ - M v₂).PosDef)) ∧
      (∀ v ∈ Set.Ico 0 vhat,
        0 ≤ (M v).trace.re ∧
        (∀ w : Fin 3 → ℝ, 0 ≤ (star (Complex.ofReal ∘ w) ⬝ᵥ (M v *ᵥ (Complex.ofReal ∘ w))).re) ∧
        (∀ w : Fin 3 → ℝ, w ≠ 0 →
          0 < (star (Complex.ofReal ∘ w) ⬝ᵥ (M v *ᵥ (Complex.ofReal ∘ w))).re)) ∧
      (∀ v ∈ Set.Ico 0 vhat,
        ((M v).map Complex.re).PosDef ∧ ((M v).PosDef ↔ 0 < (M v).det.re)) := by
  intro M
  have hY_symm : Y.IsSymm := isHermitian_iff_isSymm.mp hY.isHermitian
  have hT := strohFamilyT_posDef_of_isMatrixLimitingSpeed hX hY_symm hvhat
  have hT0 : ∀ θ : ℝ, (Matrix.strohFamilyT X Y Z θ).PosDef := by
    simpa using hT 0 ⟨le_rfl, hvhat.1⟩
  refine ⟨fun v hv ↦ Matrix.surfaceImpedanceMatrix_isHermitian (hT v hv),
    ⟨Matrix.deriv_surfaceImpedanceMatrix_zero k hT0,
      fun hk v hv ↦ Matrix.deriv_surfaceImpedanceMatrix_neg_posDef hk hv.1
        (hT v ⟨hv.1.le, hv.2⟩),
      fun hk _ _ hv₁ hv₂ hlt ↦ Matrix.surfaceImpedanceMatrix_sub_posDef hk hT hv₁ hv₂ hlt⟩,
    fun v hv ↦ ⟨Matrix.surfaceImpedanceMatrix_trace_re_nonneg (hT v hv),
      fun w ↦ ?_,
      fun w hw ↦ Matrix.surfaceImpedanceMatrix_real_quad_pos (hT v hv) hw⟩,
    fun v hv ↦ ?_⟩
  · by_cases hw : w = 0
    · subst hw; simp
    · exact (Matrix.surfaceImpedanceMatrix_real_quad_pos (hT v hv) hw).le
  · have hHerm := Matrix.surfaceImpedanceMatrix_isHermitian (hT v hv)
    have hRe := Matrix.surfaceImpedanceMatrix_map_re_posDef (hT v hv)
    exact ⟨hRe, hHerm.posDef_iff_det_re_pos_of_realPart_fin3 hRe⟩

/-- Uniqueness of subsonic secular roots `det M_v = 0` on `[0, vhat)` for `k ≠ 0`. -/
theorem fuMielke_item4_secular_unique {X Y Z : Matrix (Fin 3) (Fin 3) ℝ} {k vhat : ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) (hk : k ≠ 0) (hvhat : IsMatrixLimitingSpeed X Y Z k vhat)
    {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ Set.Ico 0 vhat) (hv₂ : v₂ ∈ Set.Ico 0 vhat)
    (hdet₁ : (Matrix.surfaceImpedanceMatrix X (Y - (k ^ 2 * v₁ ^ 2) • 1) Z).det = 0)
    (hdet₂ : (Matrix.surfaceImpedanceMatrix X (Y - (k ^ 2 * v₂ ^ 2) • 1) Z).det = 0) :
    v₁ = v₂ :=
  Matrix.surfaceImpedanceMatrix_det_eq_zero_unique_fin3 hk
    (strohFamilyT_posDef_of_isMatrixLimitingSpeed hX (isHermitian_iff_isSymm.mp hY.isHermitian)
      hvhat)
    hv₁ hv₂ hdet₁ hdet₂

/-- **Fu–Mielke Theorem 5.2, Item 4 (repaired)**: for `X, Y ≻ 0`, `k ≠ 0`, and
`IsMatrixLimitingSpeed X Y Z k vhat`, the secular equation `det M_v = 0` admits a unique subsonic
root `v ∈ [0, vhat)` if and only if `0 ≤ (M_0).det.re` and either `(M_0).det.re = 0` or
`(M_v).det.re < 0` for some `v ∈ (0, vhat)`. -/
theorem fuMielke_item4_secular_iff {X Y Z : Matrix (Fin 3) (Fin 3) ℝ} {k vhat : ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) (hk : k ≠ 0) (hvhat : IsMatrixLimitingSpeed X Y Z k vhat) :
    (∃! v, v ∈ Set.Ico 0 vhat ∧
        (Matrix.surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z).det = 0) ↔
      0 ≤ (Matrix.surfaceImpedanceMatrix X Y Z).det.re ∧
        ((Matrix.surfaceImpedanceMatrix X Y Z).det.re = 0 ∨
          ∃ v ∈ Set.Ioo 0 vhat,
            (Matrix.surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z).det.re < 0) :=
  Matrix.existsUnique_surfaceImpedanceMatrix_det_eq_zero_fin3 hk hvhat.1
    (strohFamilyT_posDef_of_isMatrixLimitingSpeed hX (isHermitian_iff_isSymm.mp hY.isHermitian)
      hvhat)

/-! ### Counterexamples to Unguarded Claims in Fu–Mielke Theorem 5.2 -/

private lemma strohFamilyT_one_one_skew_posDef (Z : Matrix (Fin 3) (Fin 3) ℝ)
    (hZ : Zᵀ = -Z) :
    ∀ v ∈ Set.Ico (0 : ℝ) 1, ∀ θ : ℝ,
      (Matrix.strohFamilyT (1 : Matrix (Fin 3) (Fin 3) ℝ)
        (1 - (1 ^ 2 * v ^ 2) • 1) Z θ).PosDef := by
  intro v hv θ
  have hZ_add : Z + Zᵀ = 0 := by rw [hZ, add_neg_cancel]
  have hc_pos : 0 < Real.cos θ ^ 2 + Real.sin θ ^ 2 * (1 - v ^ 2) := by
    have hv2 : v ^ 2 < 1 := by nlinarith [hv.1, hv.2]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
  have heq : Matrix.strohFamilyT (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (1 - (1 ^ 2 * v ^ 2) • 1) Z θ =
      (Real.cos θ ^ 2 + Real.sin θ ^ 2 * (1 - v ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp only [Matrix.strohFamilyT_def, hZ_add, smul_zero, sub_zero, one_pow, one_mul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact PosDef.one.smul hc_pos

private lemma isMatrixLimitingSpeed_one_one_skew (Z : Matrix (Fin 3) (Fin 3) ℝ) (hZ : Zᵀ = -Z) :
    IsMatrixLimitingSpeed (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 Z 1 1 := by
  refine ⟨zero_lt_one, fun v hv r ↦ ?_⟩
  have hZ_add : Z + Zᵀ = 0 := by rw [hZ, add_neg_cancel]
  have hc_pos : 0 < r ^ 2 + (1 - v ^ 2) := by
    have hv2 : v ^ 2 < 1 := by nlinarith [hv.1, hv.2]
    nlinarith [sq_nonneg r]
  have heq : (r ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + r • (Z + Zᵀ) +
      (1 - (1 ^ 2 * v ^ 2) • 1) = (r ^ 2 + (1 - v ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp only [hZ_add, smul_zero, add_zero, one_pow, one_mul, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [heq, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  exact pow_ne_zero 3 hc_pos.ne'

private lemma surfaceImpedanceMatrix_one_one_skew (Z : Matrix (Fin 3) (Fin 3) ℝ) (hZ : Zᵀ = -Z)
    {v : ℝ} (hv : v ∈ Set.Ico (0 : ℝ) 1) :
    Matrix.surfaceImpedanceMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (1 - (1 ^ 2 * v ^ 2) • 1) Z =
      ((Real.sqrt (1 - v ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
        Complex.I • Z.map Complex.ofReal := by
  symm
  set s : ℝ := Real.sqrt (1 - v ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [hv.1, hv.2])
  have hs_sq : s ^ 2 = 1 - v ^ 2 := Real.sq_sqrt (by nlinarith [hv.1, hv.2])
  have hZTℂ : (Zᵀ).map Complex.ofReal = -Z.map Complex.ofReal := by
    rw [hZ]; ext i j; simp
  have hXinvℂ : ((1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹).map Complex.ofReal =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    simp [Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]
  refine Matrix.surfaceImpedanceMatrix_unique (strohFamilyT_one_one_skew_posDef Z hZ v hv) ?_ ?_
  · rw [hXinvℂ, hZTℂ, smul_neg, ← sub_eq_add_neg, add_sub_cancel_right, Matrix.mul_one]
    ext i j
    simp only [one_pow, one_mul, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hsℂ : (s : ℂ) * (s : ℂ) = ((1 - v ^ 2 : ℝ) : ℂ) := by
        norm_cast; linarith [hs_sq]
      have hsum : ∑ x : Fin 3, ((s : ℂ) * if i = x then 1 else 0) *
          ((s : ℂ) * if x = i then 1 else 0) = (s : ℂ) * (s : ℂ) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsum, hsℂ]
      simp
    · simp [hij]
  · rw [hXinvℂ, hZTℂ, smul_neg, ← sub_eq_add_neg, add_sub_cancel_right, Matrix.one_mul]
    intro μ hμ
    by_cases hμs : μ = (s : ℂ)
    · rw [hμs]; simpa using hs_pos
    · exfalso
      apply spectrum.mem_iff.mp hμ
      have hdiff : algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) μ -
          (s : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
          (μ - (s : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        rw [Algebra.algebraMap_eq_smul_one, sub_smul]
      rw [hdiff, isUnit_iff_exists_inv]
      refine ⟨(μ - (s : ℂ))⁻¹ • 1, ?_⟩
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hμs), one_smul, Matrix.one_mul]

/-- **Counterexample to unguarded Item 3b (`waves-voids.tex:718`)**: at `v = 0 ∈ [0, vhat)`,
`deriv (fun v ↦ M_v) 0 = 0`, so `(-deriv M_v 0)` is NOT positive definite. -/
theorem fuMielke_item3b_zero_counterexample :
    ∃ X Y Z : Matrix (Fin 3) (Fin 3) ℝ, ∃ k vhat : ℝ,
      X.PosDef ∧ Y.PosDef ∧ k ≠ 0 ∧ IsMatrixLimitingSpeed X Y Z k vhat ∧
      (0 : ℝ) ∈ Set.Ico 0 vhat ∧
      deriv (fun v ↦ Matrix.surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z) 0 = 0 ∧
      ¬ (-deriv (fun v ↦
        Matrix.surfaceImpedanceMatrix X (Y - (k ^ 2 * v ^ 2) • 1) Z) 0).PosDef := by
  refine ⟨1, 1, 0, 1, 1, PosDef.one, PosDef.one, one_ne_zero,
    isMatrixLimitingSpeed_one_one_skew 0 (by simp), ⟨le_rfl, zero_lt_one⟩, ?_, ?_⟩
  · have hT0 : ∀ θ : ℝ,
        (Matrix.strohFamilyT (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 θ).PosDef := by
      simpa using strohFamilyT_one_one_skew_posDef 0 (by simp) 0 ⟨le_rfl, zero_lt_one⟩
    exact Matrix.deriv_surfaceImpedanceMatrix_zero 1 hT0
  · have hT0 : ∀ θ : ℝ,
        (Matrix.strohFamilyT (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 θ).PosDef := by
      simpa using strohFamilyT_one_one_skew_posDef 0 (by simp) 0 ⟨le_rfl, zero_lt_one⟩
    rw [Matrix.deriv_surfaceImpedanceMatrix_zero 1 hT0, neg_zero]
    intro hpd
    have hdet : (0 : Matrix (Fin 3) (Fin 3) ℂ).det ≠ 0 := (Matrix.PosDef.det_pos hpd).ne'
    simp at hdet

/-- **Counterexamples to unguarded Item 3d (`waves-voids.tex:720`) and Item 4
(`waves-voids.tex:726`)**:
1. For `X = Y = 1`, `Z = 0`, `k = 1`, `vhat = 1`, we have `M_v = √(1 - v²) • 1 ≻ 0` and
   `det M_v ≠ 0` everywhere on `[0, 1)`, so there is NO subsonic root of `det M_v = 0`.
2. From `Matrix.surfaceImpedanceMatrix_secular_fin3_witness`, there exist `X₂, Y₂ ≻ 0` and `Z₂`
   with limiting speed `1` where `M_v` vanishes in determinant at `v = √3 / 2 ∈ (0, 1)`, so
   `M_v` is NOT positive definite at `v = √3 / 2`. -/
theorem fuMielke_item3d_and_item4_pos_no_root_counterexample :
    (IsMatrixLimitingSpeed (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 1 1 ∧
      (∀ v ∈ Set.Ico (0 : ℝ) 1,
        Matrix.surfaceImpedanceMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
            (1 - (1 ^ 2 * v ^ 2) • 1) 0 =
          ((Real.sqrt (1 - v ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
      (∀ v ∈ Set.Ico (0 : ℝ) 1,
        (Matrix.surfaceImpedanceMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
            (1 - (1 ^ 2 * v ^ 2) • 1) 0).PosDef ∧
        (Matrix.surfaceImpedanceMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
            (1 - (1 ^ 2 * v ^ 2) • 1) 0).det ≠ 0) ∧
      ¬ ∃ v ∈ Set.Ico (0 : ℝ) 1,
        (Matrix.surfaceImpedanceMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
            (1 - (1 ^ 2 * v ^ 2) • 1) 0).det = 0) ∧
    (∃ X₂ Y₂ Z₂ : Matrix (Fin 3) (Fin 3) ℝ,
      X₂.PosDef ∧ Y₂.PosDef ∧ IsMatrixLimitingSpeed X₂ Y₂ Z₂ 1 1 ∧
      0 < (Matrix.surfaceImpedanceMatrix X₂ Y₂ Z₂).det.re ∧
      (∃ v ∈ Set.Ioo (0 : ℝ) 1,
        (Matrix.surfaceImpedanceMatrix X₂ (Y₂ - (1 ^ 2 * v ^ 2) • 1) Z₂).det = 0 ∧
        ¬ (Matrix.surfaceImpedanceMatrix X₂ (Y₂ - (1 ^ 2 * v ^ 2) • 1) Z₂).PosDef) ∧
      (∃! v, v ∈ Set.Ico (0 : ℝ) 1 ∧
        (Matrix.surfaceImpedanceMatrix X₂ (Y₂ - (1 ^ 2 * v ^ 2) • 1) Z₂).det = 0)) := by
  constructor
  · have hM : ∀ v ∈ Set.Ico (0 : ℝ) 1,
        Matrix.surfaceImpedanceMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
            (1 - (1 ^ 2 * v ^ 2) • 1) 0 =
          ((Real.sqrt (1 - v ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := fun v hv ↦ by
      simpa using surfaceImpedanceMatrix_one_one_skew 0 (by simp) hv
    have hpd : ∀ v ∈ Set.Ico (0 : ℝ) 1,
        (Matrix.surfaceImpedanceMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
            (1 - (1 ^ 2 * v ^ 2) • 1) 0).PosDef ∧
        (Matrix.surfaceImpedanceMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
            (1 - (1 ^ 2 * v ^ 2) • 1) 0).det ≠ 0 := by
      intro v hv
      rw [hM v hv]
      have hs_pos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hv.1, hv.2])
      have hsmul : ((Real.sqrt (1 - v ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
          Real.sqrt (1 - v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        ext i j; simp [Complex.real_smul]
      refine ⟨by rw [hsmul]; exact PosDef.one.smul hs_pos, ?_⟩
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
      exact pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hs_pos.ne')
    exact ⟨isMatrixLimitingSpeed_one_one_skew 0 (by simp), hM, hpd,
      fun ⟨v, hv, hdet⟩ ↦ (hpd v hv).2 hdet⟩
  · obtain ⟨X₂, Y₂, Z₂, hT₂, hM₀_pos, _, hexistsUnique, hroot⟩ :=
      Matrix.surfaceImpedanceMatrix_secular_fin3_witness
    have hX₂ : X₂.PosDef := by
      simpa using hT₂ 0 ⟨le_rfl, zero_lt_one⟩ 0
    have hY₂ : Y₂.PosDef := by
      simpa [Matrix.strohFamilyT_def] using hT₂ 0 ⟨le_rfl, zero_lt_one⟩ (Real.pi / 2)
    have hY₂_symm : Y₂.IsSymm := isHermitian_iff_isSymm.mp hY₂.isHermitian
    have hvhat₂ : IsMatrixLimitingSpeed X₂ Y₂ Z₂ 1 1 := by
      refine ⟨zero_lt_one, fun v hv ↦ ?_⟩
      exact (Matrix.strohFamilyT_posDef_iff_det_pencil_ne_zero hX₂
        (hY₂_symm.sub (Matrix.isSymm_one.smul _))).mp (hT₂ v hv)
    have hmem : Real.sqrt 3 / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
      have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hs3_lt : Real.sqrt 3 < 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
      exact ⟨by positivity, by linarith⟩
    have hnot_pd : ¬ (Matrix.surfaceImpedanceMatrix X₂
        (Y₂ - (1 ^ 2 * (Real.sqrt 3 / 2) ^ 2) • 1) Z₂).PosDef := by
      intro hpd
      have hdet_ne := (Matrix.PosDef.det_pos hpd).ne'
      exact hdet_ne hroot
    exact ⟨X₂, Y₂, Z₂, hX₂, hY₂, hvhat₂, hM₀_pos,
      ⟨Real.sqrt 3 / 2, hmem, hroot, hnot_pd⟩, hexistsUnique⟩

/-- **Counterexample with negative static determinant (`det M_0 = -3 < 0`)**: with `X = Y = 1`,
skew-symmetric `Z` (`Z_{01} = 2, Z_{10} = -2`), `k = 1`, and `vhat = 1`, we have
`M_v = √(1 - v²) • 1 + i Z` on `[0, 1)`, so `det M_0 = -3 < 0`, `¬ M_0.PosDef`, and `det M_v ≠ 0`
everywhere on `[0, 1)` (refuting both unconditional Item 3d at `v = 0` and Item 4). -/
theorem fuMielke_item4_neg_static_det_counterexample :
    ∃ X Y Z : Matrix (Fin 3) (Fin 3) ℝ,
      X.PosDef ∧ Y.PosDef ∧ IsMatrixLimitingSpeed X Y Z 1 1 ∧
      (∀ v ∈ Set.Ico (0 : ℝ) 1,
        Matrix.surfaceImpedanceMatrix X (Y - (1 ^ 2 * v ^ 2) • 1) Z =
          ((Real.sqrt (1 - v ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
            Complex.I • Z.map Complex.ofReal) ∧
      (Matrix.surfaceImpedanceMatrix X Y Z).det = (-3 : ℂ) ∧
      (Matrix.surfaceImpedanceMatrix X Y Z).det.re < 0 ∧
      ¬ (Matrix.surfaceImpedanceMatrix X Y Z).PosDef ∧
      ¬ ∃ v ∈ Set.Ico (0 : ℝ) 1,
        (Matrix.surfaceImpedanceMatrix X (Y - (1 ^ 2 * v ^ 2) • 1) Z).det = 0 := by
  let X : Matrix (Fin 3) (Fin 3) ℝ := 1
  let Y : Matrix (Fin 3) (Fin 3) ℝ := 1
  let Z : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then (2 : ℝ) else if i = 1 ∧ j = 0 then (-2 : ℝ) else 0
  have hZ_skew : Zᵀ = -Z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
  have hM : ∀ v ∈ Set.Ico (0 : ℝ) 1,
      Matrix.surfaceImpedanceMatrix X (Y - (1 ^ 2 * v ^ 2) • 1) Z =
        ((Real.sqrt (1 - v ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
          Complex.I • Z.map Complex.ofReal :=
    fun v hv ↦ surfaceImpedanceMatrix_one_one_skew Z hZ_skew hv
  have hdet_formula : ∀ v ∈ Set.Ico (0 : ℝ) 1,
      (Matrix.surfaceImpedanceMatrix X (Y - (1 ^ 2 * v ^ 2) • 1) Z).det =
        ((Real.sqrt (1 - v ^ 2) * (-(3 + v ^ 2)) : ℝ) : ℂ) := by
    intro v hv
    rw [hM v hv, Matrix.det_fin_three]
    have hmul_sqrt : Real.sqrt (1 - v ^ 2) * Real.sqrt (1 - v ^ 2) = 1 - v ^ 2 :=
      Real.mul_self_sqrt (by nlinarith [hv.1, hv.2])
    apply Complex.ext
    · simp only [Z, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
        Matrix.of_apply, smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      norm_num
      rw [hmul_sqrt]
      ring
    · simp only [Z, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
        Matrix.of_apply, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      norm_num
  have hM0_det : (Matrix.surfaceImpedanceMatrix X Y Z).det = (-3 : ℂ) := by
    have h0 := hdet_formula 0 ⟨le_rfl, zero_lt_one⟩
    simpa using h0
  have hM0_not_pd : ¬ (Matrix.surfaceImpedanceMatrix X Y Z).PosDef := by
    intro hpd
    have hdet_pos : 0 < (Matrix.surfaceImpedanceMatrix X Y Z).det := Matrix.PosDef.det_pos hpd
    have hre : 0 < (Matrix.surfaceImpedanceMatrix X Y Z).det.re :=
      (Complex.pos_iff.mp hdet_pos).1
    rw [hM0_det] at hre
    norm_num at hre
  have hno_root : ¬ ∃ v ∈ Set.Ico (0 : ℝ) 1,
      (Matrix.surfaceImpedanceMatrix X (Y - (1 ^ 2 * v ^ 2) • 1) Z).det = 0 := by
    rintro ⟨v, hv, hdet⟩
    rw [hdet_formula v hv, Complex.ofReal_eq_zero, mul_eq_zero] at hdet
    have hs_pos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hv.1, hv.2])
    have h3_pos : 0 < 3 + v ^ 2 := by positivity
    rcases hdet with hs0 | h30
    · linarith
    · linarith
  refine ⟨X, Y, Z, PosDef.one, PosDef.one, isMatrixLimitingSpeed_one_one_skew Z hZ_skew, hM,
    hM0_det, ?_, hM0_not_pd, hno_root⟩
  rw [hM0_det]
  norm_num

end Papers.arxiv_2309_16147
end
