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

public import Papers.arxiv_2309_16147.Defs

import PaperLib.Analysis.Matrix.SurfaceImpedanceVelocity

/-!
# Closed-Form Static Surface Impedance Matrix, Positivity, and Counterexamples

This module formalizes the static (`v = 0`) surface impedance matrix
`ℳ_0 = M.voidImpedanceMatrix k 0` for isotropic elastic materials with micro-voids
(`arXiv:2309.16147v1`, Section 7) under standard Lean axioms:

1. **Direct `v = 0` Stroh pencil positivity**:
   Factors `det (r² • voidT k + r • (voidR k + (voidR k)ᵀ) + voidQ k)` explicitly and proves
   `∀ θ, (strohFamilyT (M.voidT k) (M.voidQ k) (M.voidR k) θ).PosDef` under
   `M.IsWaveAdmissible` and `k ≠ 0` via `Matrix.strohFamilyT_posDef_iff_det_pencil_ne_zero`.
2. **Closed-form static surface impedance matrix (`voidImpedanceMatrix_zero_eq`)**:
   Verifies `M.staticImpedanceMatrixFormula k` for `ℳ_0` by solving the Fu–Mielke algebraic
   Riccati equation and proving `det (μ • 1 - ℰ_0) = (μ - 1)^2 * (μ - s)` with `s > 1`.
3. **Exact static determinant and positivity under `HasPositiveEnergy`**:
   Establishes `voidImpedanceMatrix_zero_det_eq`, the sign criterion
   `voidImpedanceMatrix_zero_det_re_pos_iff`, and positivity `0 < (ℳ_0).det.re` and `ℳ_0.PosDef`
   under `M.HasPositiveEnergy`.
4. **Negative static-determinant counterexamples under `IsWaveAdmissible`**:
   Exhibits compiling `IsWaveAdmissible` media with `(ℳ_0).det.re < 0` and `¬ ℳ_0.PosDef` in
   both non-classical elastic regimes (`E > 0, ν > 1` and `E < 0, ν < -1`), plus an explicit
   `RelaxedMicromorphicMedium` instance (`R.toMicroVoids`) in the `E < 0, ν < -1` regime.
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

private lemma inv_mul_of_posDef3 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)

private lemma mul_diag_left3 (d₀ d₁ d₂ : ℝ) (x₀₀ x₀₁ x₀₂ x₁₀ x₁₁ x₁₂ x₂₀ x₂₁ x₂₂ : ℂ) :
    (Matrix.diagonal ![d₀, d₁, d₂]).map Complex.ofReal *
        Matrix.of ![![x₀₀, x₀₁, x₀₂], ![x₁₀, x₁₁, x₁₂], ![x₂₀, x₂₁, x₂₂]] =
      Matrix.of ![![(d₀ : ℂ) * x₀₀, (d₀ : ℂ) * x₀₁, (d₀ : ℂ) * x₀₂],
        ![(d₁ : ℂ) * x₁₀, (d₁ : ℂ) * x₁₁, (d₁ : ℂ) * x₁₂],
        ![(d₂ : ℂ) * x₂₀, (d₂ : ℂ) * x₂₁, (d₂ : ℂ) * x₂₂]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

namespace MicroVoidsMedium

variable (M : MicroVoidsMedium)

/-! ### 1. Closed-Form Static Parameters and Matrix Formula -/

/-- Out-of-plane void decay exponent `s > 1` at `v = 0` and wave number `k`. -/
def staticDecayRate (k : ℝ) : ℝ :=
  √(1 + ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2) / (k ^ 2 * M.α * (M.lamE + 2 * M.μe)))

theorem staticDecayRate_def (k : ℝ) : M.staticDecayRate k =
    √(1 + ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2) /
      (k ^ 2 * M.α * (M.lamE + 2 * M.μe))) := by rfl

/-- Dimensionless static macro-void coupling parameter `K ≥ 0`. -/
def staticCouplingFactor (k : ℝ) : ℝ :=
  M.β ^ 2 / (k ^ 2 * M.α * (M.lamE + 2 * M.μe) ^ 2 * (M.staticDecayRate k + 1) ^ 2)

theorem staticCouplingFactor_def (k : ℝ) : M.staticCouplingFactor k =
    M.β ^ 2 / (k ^ 2 * M.α * (M.lamE + 2 * M.μe) ^ 2 * (M.staticDecayRate k + 1) ^ 2) := by rfl

/-- Static impedance diagonal parameter `A` in `rawStaticImpedanceMatrix`. -/
def staticImpedanceA (k : ℝ) : ℝ :=
  2 * M.μe * (M.lamE + 2 * M.μe) /
    ((M.lamE + 2 * M.μe) + M.μe + M.μe * (M.lamE + 2 * M.μe) * M.staticCouplingFactor k)

theorem staticImpedanceA_def (k : ℝ) : M.staticImpedanceA k =
    2 * M.μe * (M.lamE + 2 * M.μe) /
      ((M.lamE + 2 * M.μe) + M.μe +
        M.μe * (M.lamE + 2 * M.μe) * M.staticCouplingFactor k) := by rfl

/-- Static impedance displacement-void coupling coefficient `C`. -/
def staticImpedanceC (k : ℝ) : ℝ :=
  M.β * M.staticImpedanceA k / ((M.lamE + 2 * M.μe) * (M.staticDecayRate k + 1))

theorem staticImpedanceC_def (k : ℝ) : M.staticImpedanceC k =
    M.β * M.staticImpedanceA k / ((M.lamE + 2 * M.μe) * (M.staticDecayRate k + 1)) := by rfl

/-- Static impedance void-diffusion diagonal coefficient `F`. -/
def staticImpedanceF (k : ℝ) : ℝ :=
  M.α * (M.staticDecayRate k + M.staticCouplingFactor k * M.staticImpedanceA k)

theorem staticImpedanceF_def (k : ℝ) : M.staticImpedanceF k =
    M.α * (M.staticDecayRate k + M.staticCouplingFactor k * M.staticImpedanceA k) := by rfl

/-- Unrescaled closed-form static surface impedance matrix `ℳ_{0, raw}` at `v = 0`. -/
def rawStaticImpedanceMatrix (k : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let A := M.staticImpedanceA k; let C := M.staticImpedanceC k; let F := M.staticImpedanceF k
  Matrix.of
    ![![(k ^ 2 * A : ℂ), -Complex.I * (k ^ 2 * (2 * M.μe - A) : ℂ), (k * C : ℂ)],
      ![Complex.I * (k ^ 2 * (2 * M.μe - A) : ℂ), (k ^ 2 * A : ℂ), -Complex.I * (k * C : ℂ)],
      ![(k * C : ℂ), Complex.I * (k * C : ℂ), (k ^ 2 * F : ℂ)]]

theorem rawStaticImpedanceMatrix_def (k : ℝ) : M.rawStaticImpedanceMatrix k =
    Matrix.of
      ![![(k ^ 2 * M.staticImpedanceA k : ℂ),
          -Complex.I * (k ^ 2 * (2 * M.μe - M.staticImpedanceA k) : ℂ),
          (k * M.staticImpedanceC k : ℂ)],
        ![Complex.I * (k ^ 2 * (2 * M.μe - M.staticImpedanceA k) : ℂ),
          (k ^ 2 * M.staticImpedanceA k : ℂ), -Complex.I * (k * M.staticImpedanceC k : ℂ)],
        ![(k * M.staticImpedanceC k : ℂ), Complex.I * (k * M.staticImpedanceC k : ℂ),
          (k ^ 2 * M.staticImpedanceF k : ℂ)]] := by rfl

@[simp] theorem rawStaticImpedanceMatrix_apply (k : ℝ) (i j : Fin 3) :
    M.rawStaticImpedanceMatrix k i j =
      (![![(k ^ 2 * M.staticImpedanceA k : ℂ),
          -Complex.I * (k ^ 2 * (2 * M.μe - M.staticImpedanceA k) : ℂ),
          (k * M.staticImpedanceC k : ℂ)],
        ![Complex.I * (k ^ 2 * (2 * M.μe - M.staticImpedanceA k) : ℂ),
          (k ^ 2 * M.staticImpedanceA k : ℂ), -Complex.I * (k * M.staticImpedanceC k : ℂ)],
        ![(k * M.staticImpedanceC k : ℂ), Complex.I * (k * M.staticImpedanceC k : ℂ),
          (k ^ 2 * M.staticImpedanceF k : ℂ)]]) i j := by rfl

/-- Mass-normalized closed-form static surface impedance matrix
`ℳ_0 = Î^{-1/2} ℳ_{0, raw} Î^{-1/2}`. -/
def staticImpedanceMatrixFormula (k : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  M.rawInertiaInvSqrt.map Complex.ofReal * M.rawStaticImpedanceMatrix k *
    M.rawInertiaInvSqrt.map Complex.ofReal

theorem staticImpedanceMatrixFormula_def (k : ℝ) : M.staticImpedanceMatrixFormula k =
    M.rawInertiaInvSqrt.map Complex.ofReal * M.rawStaticImpedanceMatrix k *
      M.rawInertiaInvSqrt.map Complex.ofReal := by rfl

@[simp] theorem staticImpedanceMatrixFormula_apply (k : ℝ) (i j : Fin 3) :
    M.staticImpedanceMatrixFormula k i j =
      (M.rawInertiaInvSqrt.map Complex.ofReal * M.rawStaticImpedanceMatrix k *
        M.rawInertiaInvSqrt.map Complex.ofReal) i j := by rfl

/-- Squared static decay rate `s² = 1 + ((λ_e + 2 μ_e) ξ - β²) / (k² α (λ_e + 2 μ_e))`. -/
theorem staticDecayRate_sq {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible) {k : ℝ}
    (hk : k ≠ 0) :
    M.staticDecayRate k ^ 2 =
      1 + ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2) / (k ^ 2 * M.α * (M.lamE + 2 * M.μe)) := by
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨_, hm, hα, hβ⟩
  have := sq_pos_of_ne_zero hk; have : 0 < (M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2 := sub_pos.mpr hβ
  rw [staticDecayRate_def]; exact Real.sq_sqrt (by positivity)

/-- Strict inequality `1 < M.staticDecayRate k` under `IsWaveAdmissible` and `k ≠ 0`. -/
theorem one_lt_staticDecayRate {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible) {k : ℝ}
    (hk : k ≠ 0) : 1 < M.staticDecayRate k := by
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨_, hm, hα, hβ⟩
  have hden : 0 < k ^ 2 * M.α * (M.lamE + 2 * M.μe) := by have := sq_pos_of_ne_zero hk; positivity
  have hsq : 1 < M.staticDecayRate k ^ 2 := by
    rw [staticDecayRate_sq hAdm hk]; linarith [div_pos (sub_pos.mpr hβ) hden]
  have hnn : 0 ≤ M.staticDecayRate k := by rw [staticDecayRate_def]; exact Real.sqrt_nonneg _
  nlinarith

/-- Nonnegativity `0 ≤ M.staticCouplingFactor k` under `IsWaveAdmissible`. -/
theorem staticCouplingFactor_nonneg {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible) (k : ℝ) :
    0 ≤ M.staticCouplingFactor k := by
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨_, hm, hα, _⟩
  have : 0 ≤ M.staticDecayRate k := by rw [staticDecayRate_def]; exact Real.sqrt_nonneg _
  rw [staticCouplingFactor_def]; positivity

/-- Positivity of the denominator appearing in `staticImpedanceA`. -/
theorem staticImpedanceA_denom_pos {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible) (k : ℝ) :
    0 < (M.lamE + 2 * M.μe) + M.μe +
      M.μe * (M.lamE + 2 * M.μe) * M.staticCouplingFactor k := by
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨hμ, hm, _, _⟩
  have hK := staticCouplingFactor_nonneg hAdm k; positivity

/-- Positivity `0 < M.staticImpedanceA k` under `IsWaveAdmissible`. -/
theorem staticImpedanceA_pos {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible) (k : ℝ) :
    0 < M.staticImpedanceA k := by
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨hμ, hm, _, _⟩; rw [staticImpedanceA_def]
  exact div_pos (mul_pos (mul_pos (by norm_num) hμ) hm) (staticImpedanceA_denom_pos hAdm k)

/-! ### 2. Direct `v = 0` Pencil Factorization and `strohFamilyT` Positivity -/

private lemma rawInertiaInvSqrt_det_sq (M : MicroVoidsMedium) :
    M.rawInertiaInvSqrt.det ^ 2 = (M.ρ₀ ^ 3 * M.ϰ)⁻¹ := by
  have hdet : M.rawInertiaInvSqrt.det = (√M.ρ₀)⁻¹ * (√M.ρ₀)⁻¹ * (√(M.ρ₀ * M.ϰ))⁻¹ := by
    rw [M.rawInertiaInvSqrt_def, Matrix.det_diagonal, Fin.prod_univ_three]; rfl
  rw [hdet, mul_pow, mul_pow]; simp only [inv_pow, Real.sq_sqrt M.hρ₀.le,
    Real.sq_sqrt (mul_pos M.hρ₀ M.hϰ).le]; field_simp [M.hρ₀.ne', M.hϰ.ne']

/-- Exact polynomial factorization of the `v = 0` quadratic pencil determinant
`det (r² • voidT k + r • (voidR k + (voidR k)ᵀ) + voidQ k)`. -/
theorem voidPencil_zero_det_eq (M : MicroVoidsMedium) (k r : ℝ) :
    (r ^ 2 • M.voidT k + r • (M.voidR k + (M.voidR k)ᵀ) + M.voidQ k).det =
      (k ^ 2 * M.μe * (r ^ 2 + 1)) * (k ^ 2 * (r ^ 2 + 1) *
        (k ^ 2 * M.α * (M.lamE + 2 * M.μe) * (r ^ 2 + 1) +
          ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2))) / (M.ρ₀ ^ 3 * M.ϰ) := by
  obtain ⟨_, hT, hR, hQ⟩ := M.voidMatrices_eq_conj k
  have hRT : (M.voidR k)ᵀ = M.rawInertiaInvSqrt * (M.rawR k)ᵀ * M.rawInertiaInvSqrt := by
    rw [hR, Matrix.transpose_mul, Matrix.transpose_mul, M.rawInertiaInvSqrt_def,
      Matrix.diagonal_transpose, ← M.rawInertiaInvSqrt_def, Matrix.mul_assoc]
  have hP_conj : r ^ 2 • M.voidT k + r • (M.voidR k + (M.voidR k)ᵀ) + M.voidQ k =
      M.rawInertiaInvSqrt * (r ^ 2 • M.rawT k + r • (M.rawR k + (M.rawR k)ᵀ) + M.rawQ k) *
        M.rawInertiaInvSqrt := by
    rw [hRT, hT, hR, hQ]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hdet_raw : (r ^ 2 • M.rawT k + r • (M.rawR k + (M.rawR k)ᵀ) + M.rawQ k).det =
      (k ^ 2 * M.μe * (r ^ 2 + 1)) * (k ^ 2 * (r ^ 2 + 1) *
        (k ^ 2 * M.α * (M.lamE + 2 * M.μe) * (r ^ 2 + 1) +
          ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2))) := by
    rw [Matrix.det_fin_three]
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, rawT_apply, rawR_apply,
      rawQ_apply]; ring
  rw [hP_conj, Matrix.det_mul, Matrix.det_mul, hdet_raw,
    mul_right_comm, ← sq, rawInertiaInvSqrt_det_sq, inv_mul_eq_div]

/-- Uniform positive definiteness of `strohFamilyT` at `v = 0` under `IsWaveAdmissible` and
`k ≠ 0`, proved directly via the real-root-free pencil criterion. -/
theorem strohFamilyT_zero_posDef {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible) {k : ℝ}
    (hk : k ≠ 0) (θ : ℝ) :
    (Matrix.strohFamilyT (M.voidT k) (M.voidQ k) (M.voidR k) θ).PosDef := by
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨hμ, hm, hα, hβ⟩
  have hT_pd : (M.voidT k).PosDef := by
    rw [M.voidT_def]; refine (Matrix.PosDef.diagonal fun i ↦ ?_).smul (sq_pos_of_ne_zero hk)
    fin_cases i <;>
      first | exact div_pos hμ M.hρ₀ | exact div_pos (by linarith) M.hρ₀ |
        exact div_pos hα (mul_pos M.hρ₀ M.hϰ)
  have hQ_symm : (M.voidQ k).IsSymm := by
    rw [Matrix.IsSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [voidQ_apply]
  refine (Matrix.strohFamilyT_posDef_iff_det_pencil_ne_zero hT_pd hQ_symm).mpr (fun r ↦ ?_) θ
  rw [voidPencil_zero_det_eq]
  have := sq_pos_of_ne_zero hk; have : 0 < (M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2 := sub_pos.mpr hβ
  have := M.hρ₀; have := M.hϰ; positivity

/-! ### 3. Algebraic Identities, Riccati Solution, and Spectrum Verification -/

private lemma staticA_sum_id {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible) {k : ℝ} :
    M.staticImpedanceA k *
        (1 / M.μe + 1 / (M.lamE + 2 * M.μe) + M.staticCouplingFactor k) = 2 := by
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨hμ, hm, _, _⟩
  rw [staticImpedanceA_def]; field_simp [hμ.ne', hm.ne', (staticImpedanceA_denom_pos hAdm k).ne']

private lemma staticC_mul_id {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible) {k : ℝ}
    (hk : k ≠ 0) :
    M.staticImpedanceC k * ((M.lamE + 2 * M.μe) * (M.staticDecayRate k + 1)) =
      M.β * M.staticImpedanceA k := by
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨_, hm, _, _⟩
  have := one_lt_staticDecayRate hAdm hk
  rw [staticImpedanceC_def]; exact div_mul_cancel₀ _ (mul_ne_zero hm.ne' (by linarith))

private lemma staticC_sq_id {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible) {k : ℝ}
    (hk : k ≠ 0) :
    M.staticImpedanceC k ^ 2 / (k ^ 2 * M.α) =
      M.staticCouplingFactor k * M.staticImpedanceA k ^ 2 := by
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨_, hm, hα, _⟩
  have := one_lt_staticDecayRate hAdm hk
  rw [staticImpedanceC_def, staticCouplingFactor_def]
  field_simp [hk, hα.ne', hm.ne', show M.staticDecayRate k + 1 ≠ 0 by linarith]

private lemma staticC_beta_id {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible) {k : ℝ}
    (hk : k ≠ 0) :
    M.β * M.staticImpedanceC k / (k ^ 2 * M.α * (M.lamE + 2 * M.μe)) =
      M.staticCouplingFactor k * M.staticImpedanceA k * (M.staticDecayRate k + 1) := by
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨_, hm, hα, _⟩
  have := one_lt_staticDecayRate hAdm hk
  rw [staticImpedanceC_def, staticCouplingFactor_def]
  field_simp [hk, hα.ne', hm.ne', show M.staticDecayRate k + 1 ≠ 0 by linarith]

private lemma riccati_block_zero (a b₁ b₂ c₁ c₂ f d₀ d₁ d₂ q₀ q₁ q₂ q₃ : ℝ)
    (h00 : a ^ 2 * d₀ + b₁ ^ 2 * d₁ + c₁ ^ 2 * d₂ = q₀)
    (h01 : a * b₂ * d₀ - b₁ * a * d₁ + c₁ * c₁ * d₂ = 0)
    (h02 : a * c₁ * d₀ + b₁ * c₂ * d₁ + c₁ * f * d₂ = q₂)
    (h11 : b₂ ^ 2 * d₀ + a ^ 2 * d₁ + c₁ ^ 2 * d₂ = q₁)
    (h12 : -(b₂ * c₁ * d₀) + a * c₂ * d₁ - c₁ * f * d₂ = 0)
    (h22 : c₁ ^ 2 * d₀ + c₂ ^ 2 * d₁ + f ^ 2 * d₂ = q₃) :
    Matrix.of ![![(a : ℂ), -Complex.I * b₁, c₁], ![-Complex.I * b₂, a, -Complex.I * c₁],
        ![c₁, -Complex.I * c₂, f]] *
      Matrix.diagonal ![(d₀ : ℂ), d₁, d₂] *
      Matrix.of ![![(a : ℂ), Complex.I * b₂, c₁], ![Complex.I * b₁, a, Complex.I * c₂],
        ![c₁, Complex.I * c₁, f]] -
      Matrix.of ![![(q₀ : ℂ), 0, q₂], ![0, q₁, 0], ![q₂, 0, q₃]] = 0 := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, Matrix.of_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, Matrix.zero_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, neg_mul, mul_zero, add_zero,
      zero_add, sub_zero, zero_sub, neg_neg, sub_self, one_mul, zero_mul, ne_eq, one_ne_zero,
      zero_ne_one, not_false_eq_true, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
      Complex.zero_im] <;>
    first
    | ring1 | linear_combination h00 | linear_combination h01 | linear_combination -h01
    | linear_combination h02 | linear_combination h11 | linear_combination h12
    | linear_combination -h12 | linear_combination h22

private lemma rawRiccati_entries {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible) {k : ℝ}
    (hk : k ≠ 0) :
    let m := M.lamE + 2 * M.μe; let A := M.staticImpedanceA k
    let C := M.staticImpedanceC k; let F := M.staticImpedanceF k
    ((k ^ 2 * A) ^ 2 * (k ^ 2 * M.μe)⁻¹ + (k ^ 2 * (m - A)) ^ 2 * (k ^ 2 * m)⁻¹ +
        (k * C) ^ 2 * (k ^ 2 * M.α)⁻¹ = k ^ 2 * m) ∧
    (k ^ 2 * A * (k ^ 2 * (A - M.μe)) * (k ^ 2 * M.μe)⁻¹ -
        k ^ 2 * (m - A) * (k ^ 2 * A) * (k ^ 2 * m)⁻¹ +
        k * C * (k * C) * (k ^ 2 * M.α)⁻¹ = 0) ∧
    (k ^ 2 * A * (k * C) * (k ^ 2 * M.μe)⁻¹ +
        k ^ 2 * (m - A) * (k * (M.β - C)) * (k ^ 2 * m)⁻¹ +
        k * C * (k ^ 2 * F) * (k ^ 2 * M.α)⁻¹ = M.β * k) ∧
    ((k ^ 2 * (A - M.μe)) ^ 2 * (k ^ 2 * M.μe)⁻¹ + (k ^ 2 * A) ^ 2 * (k ^ 2 * m)⁻¹ +
        (k * C) ^ 2 * (k ^ 2 * M.α)⁻¹ = k ^ 2 * M.μe) ∧
    (-(k ^ 2 * (A - M.μe) * (k * C) * (k ^ 2 * M.μe)⁻¹) +
        k ^ 2 * A * (k * (M.β - C)) * (k ^ 2 * m)⁻¹ -
        k * C * (k ^ 2 * F) * (k ^ 2 * M.α)⁻¹ = 0) ∧
    ((k * C) ^ 2 * (k ^ 2 * M.μe)⁻¹ + (k * (M.β - C)) ^ 2 * (k ^ 2 * m)⁻¹ +
        (k ^ 2 * F) ^ 2 * (k ^ 2 * M.α)⁻¹ = k ^ 2 * M.α + M.ξ) := by
  intro m A C F
  set s := M.staticDecayRate k; set K := M.staticCouplingFactor k
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨hμ, hm, hα, _⟩
  have hm_ne : m ≠ 0 := hm.ne'; have hs := one_lt_staticDecayRate hAdm hk
  have hs1 : s + 1 ≠ 0 := by linarith
  have hA_sum : A * (1 / M.μe + 1 / m + K) = 2 := staticA_sum_id hAdm
  have hC_mul : C * (m * (s + 1)) = M.β * A := staticC_mul_id hAdm hk
  have hC_sq : C ^ 2 / (k ^ 2 * M.α) = K * A ^ 2 := staticC_sq_id hAdm hk
  have hC_β : M.β * C / (k ^ 2 * M.α * m) = K * A * (s + 1) := staticC_beta_id hAdm hk
  have hF_def : F = M.α * (s + K * A) := staticImpedanceF_def M k
  have hs2 : k ^ 2 * M.α * s ^ 2 = k ^ 2 * M.α + M.ξ - M.β ^ 2 / m := by
    rw [show s ^ 2 = 1 + (m * M.ξ - M.β ^ 2) / (k ^ 2 * M.α * m) from staticDecayRate_sq hAdm hk]
    field_simp [hk, hα.ne', hm_ne]; ring
  have hC_term : (k * C) ^ 2 * (k ^ 2 * M.α)⁻¹ = k ^ 2 * (K * A ^ 2) := by
    rw [← div_eq_mul_inv, show (k * C) ^ 2 / (k ^ 2 * M.α) = k ^ 2 * (C ^ 2 / (k ^ 2 * M.α)) by
      field_simp [hk, hα.ne'], hC_sq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (k ^ 2 * A) ^ 2 * (k ^ 2 * M.μe)⁻¹ + (k ^ 2 * (m - A)) ^ 2 * (k ^ 2 * m)⁻¹ +
        (k * C) ^ 2 * (k ^ 2 * M.α)⁻¹ =
        k ^ 2 * (A * (A * (1 / M.μe + 1 / m + K)) - 2 * A + m) by
      rw [hC_term]; field_simp [hk, hμ.ne', hm_ne]; ring, hA_sum]; ring
  · rw [show k ^ 2 * A * (k ^ 2 * (A - M.μe)) * (k ^ 2 * M.μe)⁻¹ -
        k ^ 2 * (m - A) * (k ^ 2 * A) * (k ^ 2 * m)⁻¹ + k * C * (k * C) * (k ^ 2 * M.α)⁻¹ =
        k ^ 2 * (A * (A * (1 / M.μe + 1 / m + K)) - 2 * A) by
      rw [show k * C * (k * C) = (k * C) ^ 2 by ring, hC_term]
      field_simp [hk, hμ.ne', hm_ne]; ring, hA_sum]; ring
  · rw [show k ^ 2 * A * (k * C) * (k ^ 2 * M.μe)⁻¹ +
        k ^ 2 * (m - A) * (k * (M.β - C)) * (k ^ 2 * m)⁻¹ +
        k * C * (k ^ 2 * F) * (k ^ 2 * M.α)⁻¹ =
        k * (C * (A * (1 / M.μe + 1 / m + K)) + C * (s - 1) - C * (s + 1) +
          (C * (m * (s + 1)) - M.β * A) / m + M.β) by
      rw [hF_def]; field_simp [hk, hμ.ne', hm_ne, hα.ne']; ring, hA_sum, hC_mul]; ring
  · rw [show (k ^ 2 * (A - M.μe)) ^ 2 * (k ^ 2 * M.μe)⁻¹ + (k ^ 2 * A) ^ 2 * (k ^ 2 * m)⁻¹ +
        (k * C) ^ 2 * (k ^ 2 * M.α)⁻¹ =
        k ^ 2 * (A * (A * (1 / M.μe + 1 / m + K)) - 2 * A + M.μe) by
      rw [hC_term]; field_simp [hk, hμ.ne', hm_ne]; ring, hA_sum]; ring
  · rw [show -(k ^ 2 * (A - M.μe) * (k * C) * (k ^ 2 * M.μe)⁻¹) +
        k ^ 2 * A * (k * (M.β - C)) * (k ^ 2 * m)⁻¹ - k * C * (k ^ 2 * F) * (k ^ 2 * M.α)⁻¹ =
        k * (-(C * (A * (1 / M.μe + 1 / m + K))) - C * (s - 1) +
          (M.β * A - C * (m * (s + 1))) / m + C * (s + 1)) by
      rw [hF_def]; field_simp [hk, hμ.ne', hm_ne, hα.ne']; ring, hA_sum, hC_mul]; ring
  · have hK_term : k ^ 2 * M.α * K ^ 2 * A ^ 2 = C ^ 2 * K := by
      have h : K * C ^ 2 = k ^ 2 * M.α * K * (C ^ 2 / (k ^ 2 * M.α)) := by field_simp [hk, hα.ne']
      rw [hC_sq] at h; linarith
    have hKA_term : k ^ 2 * M.α * K * A = M.β * C / (m * (s + 1)) := by
      rw [show k ^ 2 * M.α * K * A = k ^ 2 * M.α * (K * A * (s + 1)) / (s + 1) by
        field_simp [hs1], ← hC_β]; field_simp [hk, hα.ne', hm_ne, hs1]
    have hC_A : C ^ 2 * (1 / M.μe + 1 / m + K) = 2 * M.β * C / (m * (s + 1)) := by
      have hA_ne : A ≠ 0 := (staticImpedanceA_pos hAdm k).ne'
      rw [show C ^ 2 * (1 / M.μe + 1 / m + K) = (C / A) * C * (A * (1 / M.μe + 1 / m + K)) by
          field_simp [hA_ne], hA_sum,
        show (C / A) * C * 2 = 2 * (C * (M.β * A)) / (m * (s + 1) * A) by
          rw [← hC_mul]; field_simp [hA_ne, hm_ne, hs1]]
      field_simp [hA_ne, hm_ne, hs1]
    rw [show (k ^ 2 * F) ^ 2 * (k ^ 2 * M.α)⁻¹ =
        k ^ 2 * M.α * s ^ 2 + 2 * s * (k ^ 2 * M.α * K * A) + k ^ 2 * M.α * K ^ 2 * A ^ 2 by
        rw [hF_def]; field_simp [hk, hα.ne']; ring, hK_term,
      show (k * C) ^ 2 * (k ^ 2 * M.μe)⁻¹ + (k * (M.β - C)) ^ 2 * (k ^ 2 * m)⁻¹ +
          (k ^ 2 * M.α * s ^ 2 + 2 * s * (k ^ 2 * M.α * K * A) + C ^ 2 * K) =
        ((k * C) ^ 2 * (k ^ 2 * M.μe)⁻¹ + (k * (M.β - C)) ^ 2 * (k ^ 2 * m)⁻¹ + C ^ 2 * K) +
          (k ^ 2 * M.α * s ^ 2 + 2 * s * (k ^ 2 * M.α * K * A)) by ring,
      show (k * C) ^ 2 * (k ^ 2 * M.μe)⁻¹ + (k * (M.β - C)) ^ 2 * (k ^ 2 * m)⁻¹ + C ^ 2 * K =
        C ^ 2 * (1 / M.μe + 1 / m + K) - 2 * M.β * C / m + M.β ^ 2 / m by
        field_simp [hk, hμ.ne', hm_ne]; ring, hC_A, hKA_term, hs2]
    field_simp [hm_ne, hs1]; ring

private lemma rawZ_add_IRt (M : MicroVoidsMedium) (k : ℝ) :
    let m := M.lamE + 2 * M.μe; let A := M.staticImpedanceA k
    let C := M.staticImpedanceC k; let F := M.staticImpedanceF k
    M.rawStaticImpedanceMatrix k + Complex.I • ((M.rawR k)ᵀ).map Complex.ofReal =
      Matrix.of ![![((k ^ 2 * A : ℝ) : ℂ), Complex.I * ((k ^ 2 * (A - M.μe) : ℝ) : ℂ),
          ((k * C : ℝ) : ℂ)],
        ![Complex.I * ((k ^ 2 * (m - A) : ℝ) : ℂ), ((k ^ 2 * A : ℝ) : ℂ),
          Complex.I * ((k * (M.β - C) : ℝ) : ℂ)],
        ![((k * C : ℝ) : ℂ), Complex.I * ((k * C : ℝ) : ℂ), ((k ^ 2 * F : ℝ) : ℂ)]] := by
  intro m A C F; ext i j; fin_cases i <;> fin_cases j <;>
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, rawR_apply, A, C, F, m] <;> ring

private lemma rawRiccati_eq_zero {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible) {k : ℝ}
    (hk : k ≠ 0) :
    let Tinv : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.diagonal ![(k ^ 2 * M.μe)⁻¹, (k ^ 2 * (2 * M.μe + M.lamE))⁻¹, (k ^ 2 * M.α)⁻¹]
    (M.rawStaticImpedanceMatrix k - Complex.I • (M.rawR k).map Complex.ofReal) *
        Tinv.map Complex.ofReal *
        (M.rawStaticImpedanceMatrix k + Complex.I • ((M.rawR k)ᵀ).map Complex.ofReal) -
      (M.rawQ k).map Complex.ofReal = 0 := by
  intro Tinv
  obtain ⟨h00, h01, h02, h11, h12, h22⟩ := rawRiccati_entries hAdm hk
  set m := M.lamE + 2 * M.μe; set A := M.staticImpedanceA k
  set C := M.staticImpedanceC k; set F := M.staticImpedanceF k
  have hL : M.rawStaticImpedanceMatrix k - Complex.I • (M.rawR k).map Complex.ofReal =
      Matrix.of ![![((k ^ 2 * A : ℝ) : ℂ), -Complex.I * ((k ^ 2 * (m - A) : ℝ) : ℂ),
          ((k * C : ℝ) : ℂ)],
        ![-Complex.I * ((k ^ 2 * (A - M.μe) : ℝ) : ℂ), ((k ^ 2 * A : ℝ) : ℂ),
          -Complex.I * ((k * C : ℝ) : ℂ)],
        ![((k * C : ℝ) : ℂ), -Complex.I * ((k * (M.β - C) : ℝ) : ℂ),
          ((k ^ 2 * F : ℝ) : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, rawR_apply, A, C, F, m] <;> ring
  have hU : M.rawStaticImpedanceMatrix k + Complex.I • ((M.rawR k)ᵀ).map Complex.ofReal = _ :=
    rawZ_add_IRt M k
  have hQ : (M.rawQ k).map Complex.ofReal =
      Matrix.of ![![((k ^ 2 * m : ℝ) : ℂ), 0, ((M.β * k : ℝ) : ℂ)],
        ![0, ((k ^ 2 * M.μe : ℝ) : ℂ), 0],
        ![((M.β * k : ℝ) : ℂ), 0, ((k ^ 2 * M.α + M.ξ : ℝ) : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, rawQ_apply, m]; ring
  have hTinv : Tinv.map Complex.ofReal =
      Matrix.diagonal ![(((k ^ 2 * M.μe)⁻¹ : ℝ) : ℂ), (((k ^ 2 * m)⁻¹ : ℝ) : ℂ),
        (((k ^ 2 * M.α)⁻¹ : ℝ) : ℂ)] := by
    rw [show Tinv = Matrix.diagonal ![(k ^ 2 * M.μe)⁻¹, (k ^ 2 * m)⁻¹, (k ^ 2 * M.α)⁻¹] by
      dsimp only [Tinv]; rw [show 2 * M.μe + M.lamE = m by dsimp [m]; ring]]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hL, hU, hQ, hTinv]
  exact riccati_block_zero _ _ _ _ _ _ _ _ _ _ _ _ _ h00 h01 h02 h11 h12 h22

private lemma rawDecay_entries {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible) {k : ℝ}
    (hk : k ≠ 0) :
    let m := M.lamE + 2 * M.μe; let A := M.staticImpedanceA k
    let C := M.staticImpedanceC k; let F := M.staticImpedanceF k
    let Tinv : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.diagonal ![(k ^ 2 * M.μe)⁻¹, (k ^ 2 * (2 * M.μe + M.lamE))⁻¹, (k ^ 2 * M.α)⁻¹]
    Tinv.map Complex.ofReal *
        (M.rawStaticImpedanceMatrix k + Complex.I • ((M.rawR k)ᵀ).map Complex.ofReal) =
      Matrix.of
        ![![((A / M.μe : ℝ) : ℂ), Complex.I * (((A - M.μe) / M.μe : ℝ) : ℂ),
            ((C / (k * M.μe) : ℝ) : ℂ)],
          ![Complex.I * (((m - A) / m : ℝ) : ℂ), ((A / m : ℝ) : ℂ),
            Complex.I * (((M.β - C) / (k * m) : ℝ) : ℂ)],
          ![((C / (k * M.α) : ℝ) : ℂ), Complex.I * ((C / (k * M.α) : ℝ) : ℂ),
            ((F / M.α : ℝ) : ℂ)]] := by
  intro m A C F Tinv
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨hμ, hm, hα, _⟩
  have hm_ne : m ≠ 0 := hm.ne'
  have hT : Tinv = Matrix.diagonal ![(k ^ 2 * M.μe)⁻¹, (k ^ 2 * m)⁻¹, (k ^ 2 * M.α)⁻¹] := by
    dsimp only [Tinv]; rw [show 2 * M.μe + M.lamE = m by dsimp [m]; ring]
  rw [hT, rawZ_add_IRt M k, mul_diag_left3]; dsimp only [m, A, C, F] at *
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val] <;>
    first
    | (rw [← Complex.ofReal_mul]; congr 1; field_simp [hk, hμ.ne', hm_ne, hα.ne'])
    | (rw [mul_left_comm, ← Complex.ofReal_mul]; congr 2; field_simp [hk, hμ.ne', hm_ne, hα.ne'])

private lemma decay_charPoly_pattern (a b c d e f g h j : ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
      Matrix.of ![![(a : ℂ), Complex.I * b, c], ![Complex.I * d, e, Complex.I * f],
        ![g, Complex.I * h, j]]).det =
      z ^ 3 - ((a + e + j : ℝ) : ℂ) * z ^ 2 +
        (((a * e + b * d) + (a * j - c * g) + (e * j + f * h) : ℝ) : ℂ) * z -
        ((g * (-(b * f) - e * c) + h * (a * f - d * c) + j * (a * e + b * d) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_three]; simp
  linear_combination
    (-z * d * b + d * b * j - g * b * f - z * h * f + a * h * f - h * d * c) * Complex.I_sq

private lemma rawDecay_det_charPoly {M : MicroVoidsMedium} (hAdm : M.IsWaveAdmissible) {k : ℝ}
    (hk : k ≠ 0) (μ : ℂ) :
    let Tinv : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.diagonal ![(k ^ 2 * M.μe)⁻¹, (k ^ 2 * (2 * M.μe + M.lamE))⁻¹, (k ^ 2 * M.α)⁻¹]
    let Eraw : Matrix (Fin 3) (Fin 3) ℂ :=
      Tinv.map Complex.ofReal *
        (M.rawStaticImpedanceMatrix k + Complex.I • ((M.rawR k)ᵀ).map Complex.ofReal)
    (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Eraw).det =
      (μ - 1) ^ 2 * (μ - (M.staticDecayRate k : ℂ)) := by
  intro Tinv Eraw
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨hμ, hm, hα, _⟩
  set m := M.lamE + 2 * M.μe; set s := M.staticDecayRate k; set K := M.staticCouplingFactor k
  set A := M.staticImpedanceA k; set C := M.staticImpedanceC k; set F := M.staticImpedanceF k
  have hA_sum : A * (1 / M.μe + 1 / m + K) = 2 := staticA_sum_id hAdm
  have hC_sq : C ^ 2 / (k ^ 2 * M.α) = K * A ^ 2 := staticC_sq_id hAdm hk
  have hC_β : M.β * C / (k ^ 2 * M.α * m) = K * A * (s + 1) := staticC_beta_id hAdm hk
  have hF_def : F = M.α * (s + K * A) := staticImpedanceF_def M k
  have hc2 : A / M.μe + A / m + F / M.α = 2 + s := by
    rw [hF_def, show A / M.μe + A / m + M.α * (s + K * A) / M.α =
      A * (1 / M.μe + 1 / m + K) + s by field_simp [hμ.ne', hm.ne', hα.ne']; ring, hA_sum]
  have hc1 :
      (A / M.μe * (A / m) + (A - M.μe) / M.μe * ((m - A) / m)) +
        (A / M.μe * (F / M.α) - C / (k * M.μe) * (C / (k * M.α))) +
        (A / m * (F / M.α) + (M.β - C) / (k * m) * (C / (k * M.α))) = 1 + 2 * s := by
    rw [show A / M.μe * (A / m) + (A - M.μe) / M.μe * ((m - A) / m) =
        A * (1 / M.μe + 1 / m) - 1 by field_simp [hμ.ne', hm.ne']; ring,
      show A / M.μe * (F / M.α) - C / (k * M.μe) * (C / (k * M.α)) =
        s * (A / M.μe) + K * A * (A / M.μe) - (C ^ 2 / (k ^ 2 * M.α)) / M.μe by
        rw [hF_def]; field_simp [hk, hμ.ne', hα.ne'],
      show A / m * (F / M.α) + (M.β - C) / (k * m) * (C / (k * M.α)) =
        s * (A / m) + K * A * (A / m) + M.β * C / (k ^ 2 * M.α * m) -
          (C ^ 2 / (k ^ 2 * M.α)) / m by rw [hF_def]; field_simp [hk, hm.ne', hα.ne']; ring,
      hC_sq, hC_β, show A * (1 / M.μe + 1 / m) - 1 +
        (s * (A / M.μe) + K * A * (A / M.μe) - K * A ^ 2 / M.μe) +
        (s * (A / m) + K * A * (A / m) + K * A * (s + 1) - K * A ^ 2 / m) =
      (1 + s) * (A * (1 / M.μe + 1 / m + K)) - 1 by field_simp [hμ.ne', hm.ne']; ring, hA_sum]
    ring
  have hc0 :
      C / (k * M.α) *
          (-((A - M.μe) / M.μe * ((M.β - C) / (k * m))) - A / m * (C / (k * M.μe))) +
        C / (k * M.α) * (A / M.μe * ((M.β - C) / (k * m)) - (m - A) / m * (C / (k * M.μe))) +
        F / M.α * (A / M.μe * (A / m) + (A - M.μe) / M.μe * ((m - A) / m)) = s := by
    rw [show C / (k * M.α) *
          (-((A - M.μe) / M.μe * ((M.β - C) / (k * m))) - A / m * (C / (k * M.μe))) +
          C / (k * M.α) * (A / M.μe * ((M.β - C) / (k * m)) - (m - A) / m * (C / (k * M.μe))) =
        M.β * C / (k ^ 2 * M.α * m) - (C ^ 2 / (k ^ 2 * M.α)) * (1 / M.μe + 1 / m) by
        field_simp [hk, hμ.ne', hm.ne', hα.ne']; ring,
      show F / M.α * (A / M.μe * (A / m) + (A - M.μe) / M.μe * ((m - A) / m)) =
        (s + K * A) * (A * (1 / M.μe + 1 / m) - 1) by
        rw [hF_def]; field_simp [hμ.ne', hm.ne', hα.ne']; ring,
      hC_β, hC_sq, show K * A * (s + 1) - K * A ^ 2 * (1 / M.μe + 1 / m) +
        (s + K * A) * (A * (1 / M.μe + 1 / m) - 1) =
      s * (A * (1 / M.μe + 1 / m + K) - 1) by ring, hA_sum]; ring
  dsimp only [Eraw, Tinv]
  rw [rawDecay_entries hAdm hk, decay_charPoly_pattern, hc2, hc1, hc0]; push_cast; ring

/-- Exact closed-form static surface impedance matrix at `v = 0` under `IsWaveAdmissible` and
`k ≠ 0`. -/
theorem voidImpedanceMatrix_zero_eq (M : MicroVoidsMedium) {k : ℝ}
    (hAdm : M.IsWaveAdmissible) (hk : k ≠ 0) :
    M.voidImpedanceMatrix k 0 = M.staticImpedanceMatrixFormula k := by
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨hμ, hm, hα, _⟩
  have hT_rot := strohFamilyT_zero_posDef hAdm hk
  have hT_pd : (M.voidT k).PosDef := by simpa using hT_rot 0
  obtain ⟨hDDinv, hT_conj, hR_conj, hQ_conj⟩ := M.voidMatrices_eq_conj k
  let D := M.rawInertiaInvSqrt; let Dinv := M.rawInertiaSqrt
  let Dℂ := D.map Complex.ofReal; let Dinvℂ := Dinv.map Complex.ofReal
  have hDDinvℂ : Dℂ * Dinvℂ = 1 := by rw [← map_ofReal_mul3, hDDinv, map_ofReal_one3]
  have hDinvDℂ : Dinvℂ * Dℂ = 1 := by
    rw [← map_ofReal_mul3, mul_eq_one_comm.mp hDDinv, map_ofReal_one3]
  let Tinv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal ![(k ^ 2 * M.μe)⁻¹, (k ^ 2 * (2 * M.μe + M.lamE))⁻¹, (k ^ 2 * M.α)⁻¹]
  have hT_mul_Tinv : M.rawT k * Tinv = 1 := by
    have hm' : 2 * M.μe + M.lamE ≠ 0 := by linarith
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rawT_apply, Tinv, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hk, hμ.ne', hm', hα.ne']
  have hvoidT_inv : (M.voidT k)⁻¹ = Dinv * Tinv * Dinv := by
    have hmul : M.voidT k * (Dinv * Tinv * Dinv) = 1 := by
      rw [hT_conj]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D Dinv, hDDinv, Matrix.one_mul, ← Matrix.mul_assoc (M.rawT k),
        hT_mul_Tinv, Matrix.one_mul, hDDinv]
    rw [← mul_one (M.voidT k)⁻¹, ← hmul, ← Matrix.mul_assoc, inv_mul_of_posDef3 hT_pd,
      Matrix.one_mul]
  have hvoidRT : (M.voidR k)ᵀ = D * (M.rawR k)ᵀ * D := by
    rw [hR_conj, Matrix.transpose_mul, Matrix.transpose_mul, M.rawInertiaInvSqrt_def,
      Matrix.diagonal_transpose, ← M.rawInertiaInvSqrt_def, Matrix.mul_assoc]
  let Lraw := M.rawStaticImpedanceMatrix k - Complex.I • (M.rawR k).map Complex.ofReal
  let Uraw := M.rawStaticImpedanceMatrix k + Complex.I • ((M.rawR k)ᵀ).map Complex.ofReal
  have hM0_sub : M.staticImpedanceMatrixFormula k - Complex.I • (M.voidR k).map Complex.ofReal =
      Dℂ * Lraw * Dℂ := by
    symm; rw [staticImpedanceMatrixFormula_def, hR_conj, map_ofReal_mul3, map_ofReal_mul3]
    dsimp only [Lraw]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rfl
  have hM0_add :
      M.staticImpedanceMatrixFormula k + Complex.I • ((M.voidR k)ᵀ).map Complex.ofReal =
        Dℂ * Uraw * Dℂ := by
    symm; rw [staticImpedanceMatrixFormula_def, hvoidRT, map_ofReal_mul3, map_ofReal_mul3]
    dsimp only [Uraw]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rfl
  have hvoidT_invℂ : ((M.voidT k)⁻¹).map Complex.ofReal =
      Dinvℂ * Tinv.map Complex.ofReal * Dinvℂ := by
    rw [hvoidT_inv, map_ofReal_mul3, map_ofReal_mul3]
  have hRic :
      (M.staticImpedanceMatrixFormula k - Complex.I • (M.voidR k).map Complex.ofReal) *
          ((M.voidT k)⁻¹).map Complex.ofReal *
          (M.staticImpedanceMatrixFormula k + Complex.I • ((M.voidR k)ᵀ).map Complex.ofReal) -
        (M.voidQ k).map Complex.ofReal = 0 := by
    rw [hM0_sub, hvoidT_invℂ, hM0_add, hQ_conj, map_ofReal_mul3, map_ofReal_mul3,
      show (Dℂ * Lraw * Dℂ) * (Dinvℂ * Tinv.map Complex.ofReal * Dinvℂ) * (Dℂ * Uraw * Dℂ) =
        Dℂ * (Lraw * Tinv.map Complex.ofReal * Uraw) * Dℂ by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Dinvℂ Dℂ, hDinvDℂ, Matrix.one_mul,
            ← Matrix.mul_assoc Dℂ Dinvℂ, hDDinvℂ, Matrix.one_mul],
      ← Matrix.sub_mul, ← Matrix.mul_sub, rawRiccati_eq_zero hAdm hk,
      Matrix.mul_zero, Matrix.zero_mul]
  have hSpec :
      ∀ μ ∈ spectrum ℂ (((M.voidT k)⁻¹).map Complex.ofReal *
          (M.staticImpedanceMatrixFormula k + Complex.I • ((M.voidR k)ᵀ).map Complex.ofReal)),
        0 < μ.re := by
    intro μ hμ
    let Eraw := Tinv.map Complex.ofReal * Uraw
    let E₀ := ((M.voidT k)⁻¹).map Complex.ofReal *
      (M.staticImpedanceMatrixFormula k + Complex.I • ((M.voidR k)ᵀ).map Complex.ofReal)
    have hE₀_conj : E₀ = Dinvℂ * Eraw * Dℂ := by
      dsimp only [E₀, Eraw]; rw [hvoidT_invℂ, hM0_add]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Dinvℂ Dℂ, hDinvDℂ, Matrix.one_mul]
    have hdet0 : (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) μ - E₀).det = 0 := by
      have hnotu := spectrum.mem_iff.mp hμ
      rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnotu
    have hD_det : Dinvℂ.det * Dℂ.det = 1 := by rw [← Matrix.det_mul, hDinvDℂ, Matrix.det_one]
    rw [Algebra.algebraMap_eq_smul_one, hE₀_conj,
      show μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Dinvℂ * Eraw * Dℂ =
        Dinvℂ * (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Eraw) * Dℂ by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hDinvDℂ],
      Matrix.det_mul, Matrix.det_mul, mul_right_comm, hD_det, one_mul,
      rawDecay_det_charPoly hAdm hk μ, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero]
      at hdet0
    rcases hdet0 with rfl | rfl
    · norm_num
    · simpa using zero_lt_one.trans (one_lt_staticDecayRate hAdm hk)
  rw [voidImpedanceMatrix_def,
    show M.voidQ k - (k ^ 2 * (0 : ℝ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = M.voidQ k by simp]
  exact (Matrix.surfaceImpedanceMatrix_unique hT_rot hRic hSpec).symm

/-! ### 4. Exact Static Determinant and Positivity Under `HasPositiveEnergy` -/

private lemma det_raw_pattern (a b c f : ℝ) :
    (Matrix.of ![![(a : ℂ), -Complex.I * b, c], ![Complex.I * b, a, -Complex.I * c],
        ![(c : ℂ), Complex.I * c, f]]).det =
      ((f * (a ^ 2 - b ^ 2) - 2 * (a + b) * c ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_three]; apply Complex.ext <;> simp [-Complex.ofReal_pow]; ring

private lemma rawStaticImpedanceMatrix_det_eq (M : MicroVoidsMedium) {k : ℝ}
    (hAdm : M.IsWaveAdmissible) (hk : k ≠ 0) :
    (M.rawStaticImpedanceMatrix k).det =
      ((4 * k ^ 4 * M.μe ^ 2 *
          (M.staticDecayRate k * (M.lamE + M.μe) * (M.staticDecayRate k + 1) ^ 2 *
            (k ^ 2 * M.α * (M.lamE + 2 * M.μe)) -
            M.μe * (M.staticDecayRate k + 2) * M.β ^ 2) /
          ((M.lamE + 2 * M.μe + M.μe +
              M.μe * (M.lamE + 2 * M.μe) * M.staticCouplingFactor k) *
            (M.lamE + 2 * M.μe) * (M.staticDecayRate k + 1) ^ 2) : ℝ) : ℂ) := by
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨hμ, hm, hα, _⟩
  set m := M.lamE + 2 * M.μe; set s := M.staticDecayRate k; set K := M.staticCouplingFactor k
  set A := M.staticImpedanceA k; set C := M.staticImpedanceC k; set F := M.staticImpedanceF k
  have hs := one_lt_staticDecayRate hAdm hk; have hs1 : s + 1 ≠ 0 := by linarith
  have hD : m + M.μe + M.μe * m * K ≠ 0 := (staticImpedanceA_denom_pos hAdm k).ne'
  have hK_def : K = M.β ^ 2 / (k ^ 2 * M.α * m ^ 2 * (s + 1) ^ 2) := staticCouplingFactor_def M k
  have hA_def : A = 2 * M.μe * m / (m + M.μe + M.μe * m * K) := staticImpedanceA_def M k
  have hC_def : C = M.β * A / (m * (s + 1)) := staticImpedanceC_def M k
  have hF_def : F = M.α * (s + K * A) := staticImpedanceF_def M k
  have hM_pat : M.rawStaticImpedanceMatrix k =
      Matrix.of ![![((k ^ 2 * A : ℝ) : ℂ), -Complex.I * ((k ^ 2 * (2 * M.μe - A) : ℝ) : ℂ),
          ((k * C : ℝ) : ℂ)],
        ![Complex.I * ((k ^ 2 * (2 * M.μe - A) : ℝ) : ℂ), ((k ^ 2 * A : ℝ) : ℂ),
          -Complex.I * ((k * C : ℝ) : ℂ)],
        ![((k * C : ℝ) : ℂ), Complex.I * ((k * C : ℝ) : ℂ), ((k ^ 2 * F : ℝ) : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, C, F]
  have hdet_alg : (M.rawStaticImpedanceMatrix k).det =
      ((4 * k ^ 4 * M.μe * (k ^ 2 * F * (A - M.μe) - C ^ 2) : ℝ) : ℂ) := by
    rw [hM_pat, det_raw_pattern]; congr 1; ring
  have hscalar : 4 * k ^ 4 * M.μe * (k ^ 2 * F * (A - M.μe) - C ^ 2) =
      4 * k ^ 4 * M.μe ^ 2 *
        (s * (M.lamE + M.μe) * (s + 1) ^ 2 * (k ^ 2 * M.α * m) - M.μe * (s + 2) * M.β ^ 2) /
        ((m + M.μe + M.μe * m * K) * m * (s + 1) ^ 2) := by
    set x := M.μe * m * K; set D₀ := m + M.μe + x
    have hA_sub : A - M.μe = M.μe * (M.lamE + M.μe - x) / D₀ := by
      rw [hA_def]; field_simp [hD]; dsimp only [D₀, m]; ring
    have hF_eq : F = M.α * (s * D₀ + 2 * x) / D₀ := by
      rw [hF_def, hA_def]; field_simp [hD]; ring
    have hC_eq : C = 2 * M.μe * M.β / (D₀ * (s + 1)) := by
      rw [hC_def, hA_def]; field_simp [hD, hm.ne', hs1]
    have hβ_x : M.β ^ 2 = k ^ 2 * M.α * m * (s + 1) ^ 2 * (x / M.μe) := by
      dsimp only [x]; rw [hK_def]; field_simp [hk, hα.ne', hm.ne', hs1, hμ.ne']
    have hcore : k ^ 2 * F * (A - M.μe) - C ^ 2 =
        k ^ 2 * M.α * M.μe * (s * (M.lamE + M.μe) - (s + 2) * x) / D₀ := by
      rw [hF_eq, hA_sub, hC_eq, div_pow, mul_pow, mul_pow, mul_pow, hβ_x,
        show M.lamE + M.μe = m - M.μe by dsimp [m]; ring]
      field_simp [hD, hs1, hμ.ne']; dsimp only [D₀]; ring
    rw [hcore, show s * (M.lamE + M.μe) - (s + 2) * x =
        (s * (M.lamE + M.μe) * (s + 1) ^ 2 * (k ^ 2 * M.α * m) -
          M.μe * (s + 2) * M.β ^ 2) / (k ^ 2 * M.α * m * (s + 1) ^ 2) by
        dsimp only [x]; rw [hK_def]; field_simp [hk, hα.ne', hm.ne', hs1]]
    field_simp [hk, hα.ne', hm.ne', hs1, hD]
  rw [hdet_alg, hscalar]

/-- Exact closed-form determinant `det ℳ_0` of the static surface impedance matrix at `v = 0`. -/
theorem voidImpedanceMatrix_zero_det_eq (M : MicroVoidsMedium) {k : ℝ}
    (hAdm : M.IsWaveAdmissible) (hk : k ≠ 0) :
    (M.voidImpedanceMatrix k 0).det =
      ((4 * k ^ 4 * M.μe ^ 2 *
          (M.staticDecayRate k * (M.lamE + M.μe) * (M.staticDecayRate k + 1) ^ 2 *
            (k ^ 2 * M.α * (M.lamE + 2 * M.μe)) -
            M.μe * (M.staticDecayRate k + 2) * M.β ^ 2) /
          (M.ρ₀ ^ 3 * M.ϰ *
            (M.lamE + 2 * M.μe + M.μe +
              M.μe * (M.lamE + 2 * M.μe) * M.staticCouplingFactor k) *
            (M.lamE + 2 * M.μe) * (M.staticDecayRate k + 1) ^ 2) : ℝ) : ℂ) := by
  rw [voidImpedanceMatrix_zero_eq M hAdm hk, staticImpedanceMatrixFormula_def,
    Matrix.det_mul, Matrix.det_mul, rawStaticImpedanceMatrix_det_eq M hAdm hk]
  have hD_det : (M.rawInertiaInvSqrt.map Complex.ofReal).det =
      ((M.rawInertiaInvSqrt.det : ℝ) : ℂ) :=
    (RingHom.map_det Complex.ofRealHom M.rawInertiaInvSqrt).symm
  rw [hD_det, mul_right_comm, ← Complex.ofReal_mul, ← sq, rawInertiaInvSqrt_det_sq,
    ← Complex.ofReal_mul]
  congr 1; rw [inv_mul_eq_div, div_div]; congr 1; ring

/-- Exact sign criterion for `0 < (M.voidImpedanceMatrix k 0).det.re` retaining
`k² α (λ_e + 2 μ_e)`. -/
theorem voidImpedanceMatrix_zero_det_re_pos_iff_k_alpha (M : MicroVoidsMedium) {k : ℝ}
    (hAdm : M.IsWaveAdmissible) (hk : k ≠ 0) :
    0 < (M.voidImpedanceMatrix k 0).det.re ↔
      M.μe * (M.staticDecayRate k + 2) * M.β ^ 2 <
        M.staticDecayRate k * (M.lamE + M.μe) * (M.staticDecayRate k + 1) ^ 2 *
          (k ^ 2 * M.α * (M.lamE + 2 * M.μe)) := by
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨hμ, hm, _, _⟩
  rw [voidImpedanceMatrix_zero_det_eq M hAdm hk, Complex.ofReal_re]
  have hs := one_lt_staticDecayRate hAdm hk; have hD := staticImpedanceA_denom_pos hAdm k
  have hden : 0 < M.ρ₀ ^ 3 * M.ϰ *
      (M.lamE + 2 * M.μe + M.μe + M.μe * (M.lamE + 2 * M.μe) * M.staticCouplingFactor k) *
      (M.lamE + 2 * M.μe) * (M.staticDecayRate k + 1) ^ 2 := by
    have := M.hρ₀; have := M.hϰ; positivity
  have hpre : 0 < 4 * k ^ 4 * M.μe ^ 2 := by have := sq_pos_of_ne_zero hk; positivity
  rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hpre, sub_pos]

/-- Exact sign criterion for `0 < (M.voidImpedanceMatrix k 0).det.re` after eliminating
`k² α (λ_e + 2 μ_e)` via `k² α (λ_e + 2 μ_e) (s² - 1) = (λ_e + 2 μ_e) ξ - β²`. -/
theorem voidImpedanceMatrix_zero_det_re_pos_iff (M : MicroVoidsMedium) {k : ℝ}
    (hAdm : M.IsWaveAdmissible) (hk : k ≠ 0) :
    0 < (M.voidImpedanceMatrix k 0).det.re ↔
      M.μe * (M.staticDecayRate k + 2) * (M.staticDecayRate k - 1) * M.β ^ 2 <
        (M.lamE + M.μe) * M.staticDecayRate k * (M.staticDecayRate k + 1) *
          ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2) := by
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨_, hm, hα, _⟩
  rw [voidImpedanceMatrix_zero_det_re_pos_iff_k_alpha M hAdm hk]
  set s := M.staticDecayRate k
  have hs1 : 0 < s - 1 := sub_pos.mpr (one_lt_staticDecayRate hAdm hk)
  have h_id : (s + 1) * (s - 1) * (k ^ 2 * M.α * (M.lamE + 2 * M.μe)) =
      (M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2 := by
    rw [show (s + 1) * (s - 1) = s ^ 2 - 1 by ring, staticDecayRate_sq hAdm hk,
      add_sub_cancel_left]
    field_simp [hk, hα.ne', hm.ne']
  rw [← mul_lt_mul_iff_left₀ hs1,
    show M.μe * (s + 2) * M.β ^ 2 * (s - 1) = M.μe * (s + 2) * (s - 1) * M.β ^ 2 by ring,
    show s * (M.lamE + M.μe) * (s + 1) ^ 2 * (k ^ 2 * M.α * (M.lamE + 2 * M.μe)) * (s - 1) =
      (M.lamE + M.μe) * s * (s + 1) *
        ((s + 1) * (s - 1) * (k ^ 2 * M.α * (M.lamE + 2 * M.μe))) by ring, h_id]

/-- Under `IsWaveAdmissible` and `k ≠ 0`, `M.voidImpedanceMatrix k 0` is positive definite if and
only if `(M.voidImpedanceMatrix k 0).det.re > 0`. -/
theorem voidImpedanceMatrix_zero_posDef_iff (M : MicroVoidsMedium) {k : ℝ}
    (hAdm : M.IsWaveAdmissible) (hk : k ≠ 0) :
    (M.voidImpedanceMatrix k 0).PosDef ↔ 0 < (M.voidImpedanceMatrix k 0).det.re := by
  have hT_rot := strohFamilyT_zero_posDef hAdm hk
  rw [voidImpedanceMatrix_def,
    show M.voidQ k - (k ^ 2 * (0 : ℝ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = M.voidQ k by simp]
  exact (Matrix.surfaceImpedanceMatrix_isHermitian hT_rot).posDef_iff_det_re_pos_of_realPart_fin3
    (Matrix.surfaceImpedanceMatrix_map_re_posDef hT_rot)

/-- Unconditional positivity of `det ℳ_0` under `HasPositiveEnergy` and `k ≠ 0`. -/
theorem HasPositiveEnergy.voidImpedanceMatrix_zero_det_pos {M : MicroVoidsMedium}
    (h : M.HasPositiveEnergy) {k : ℝ} (hk : k ≠ 0) :
    0 < (M.voidImpedanceMatrix k 0).det.re := by
  have hAdm := h.isWaveAdmissible
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨_, hm, _, hβ⟩
  rcases M.hasPositiveEnergy_iff.mp h with ⟨hK, hμ, hξ, hα, h3⟩
  rw [voidImpedanceMatrix_zero_det_re_pos_iff M hAdm hk]
  have hsum : 0 < M.lamE + M.μe := by linarith
  have hgap : 0 < (M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2 := sub_pos.mpr hβ
  have hβ_lt : M.β ^ 2 < (M.lamE + M.μe) * M.ξ := by nlinarith
  have hcoeff : M.μe * M.β ^ 2 < (M.lamE + M.μe) * ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2) := by
    nlinarith [mul_pos hm (sub_pos.mpr hβ_lt)]
  set s := M.staticDecayRate k; have hs := one_lt_staticDecayRate hAdm hk
  calc M.μe * (s + 2) * (s - 1) * M.β ^ 2 = (s + 2) * (s - 1) * (M.μe * M.β ^ 2) := by ring
    _ ≤ (s + 2) * (s - 1) * ((M.lamE + M.μe) * ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2)) :=
        mul_le_mul_of_nonneg_left hcoeff.le (mul_pos (by linarith) (by linarith)).le
    _ < s * (s + 1) * ((M.lamE + M.μe) * ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2)) :=
        mul_lt_mul_of_pos_right (by nlinarith) (mul_pos hsum hgap)
    _ = (M.lamE + M.μe) * s * (s + 1) * ((M.lamE + 2 * M.μe) * M.ξ - M.β ^ 2) := by ring

/-- Unconditional positive definiteness of `ℳ_0` under `HasPositiveEnergy` and `k ≠ 0`. -/
theorem HasPositiveEnergy.voidImpedanceMatrix_zero_posDef {M : MicroVoidsMedium}
    (h : M.HasPositiveEnergy) {k : ℝ} (hk : k ≠ 0) :
    (M.voidImpedanceMatrix k 0).PosDef :=
  (voidImpedanceMatrix_zero_posDef_iff M h.isWaveAdmissible hk).mpr
    (h.voidImpedanceMatrix_zero_det_pos hk)

end MicroVoidsMedium

/-! ### 5. Negative Static-Impedance Counterexamples Under `IsWaveAdmissible` -/

private lemma staticImpedance_neg_det_and_not_posDef {M : MicroVoidsMedium}
    (hAdm : M.IsWaveAdmissible)
    (hnum : M.staticDecayRate 1 * (M.lamE + M.μe) * (M.staticDecayRate 1 + 1) ^ 2 *
        ((1 : ℝ) ^ 2 * M.α * (M.lamE + 2 * M.μe)) -
        M.μe * (M.staticDecayRate 1 + 2) * M.β ^ 2 < 0) :
    (M.voidImpedanceMatrix 1 0).det.re < 0 ∧ ¬ (M.voidImpedanceMatrix 1 0).PosDef := by
  rcases M.isWaveAdmissible_iff.mp hAdm with ⟨hμ, hm, _, _⟩
  have hs := M.one_lt_staticDecayRate hAdm one_ne_zero
  have hK := M.staticCouplingFactor_nonneg hAdm 1
  have hD := M.staticImpedanceA_denom_pos hAdm 1
  have hdet_neg : (M.voidImpedanceMatrix 1 0).det.re < 0 := by
    rw [M.voidImpedanceMatrix_zero_det_eq hAdm one_ne_zero, Complex.ofReal_re]
    have hden : 0 < M.ρ₀ ^ 3 * M.ϰ *
        (M.lamE + 2 * M.μe + M.μe + M.μe * (M.lamE + 2 * M.μe) * M.staticCouplingFactor 1) *
        (M.lamE + 2 * M.μe) * (M.staticDecayRate 1 + 1) ^ 2 := by
      have := M.hρ₀; have := M.hϰ; positivity
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hnum) hden
  exact ⟨hdet_neg, by rw [M.voidImpedanceMatrix_zero_posDef_iff hAdm one_ne_zero]; linarith⟩

/-- Counterexample in the `E > 0, ν > 1` regime: the medium with `μ_e = 1`, `λ_e = -3/2`,
`α = ξ = 1`, `β = 0`, `ρ₀ = ϰ = 1` satisfies `IsWaveAdmissible`, `youngModulus > 0`, and
`poissonRatio > 1`, yet `(M.voidImpedanceMatrix 1 0).det.re < 0` and
`¬ (M.voidImpedanceMatrix 1 0).PosDef`. -/
theorem staticImpedance_neg_det_positiveYoung_poissonGtOne_counterexample :
    ∃ M : MicroVoidsMedium, M.IsWaveAdmissible ∧ 0 < M.youngModulus ∧ 1 < M.poissonRatio ∧
      (M.voidImpedanceMatrix 1 0).det.re < 0 ∧ ¬ (M.voidImpedanceMatrix 1 0).PosDef := by
  let M : MicroVoidsMedium :=
    { ρ₀ := 1, ϰ := 1, μe := 1, lamE := -3 / 2, α := 1, ξ := 1, β := 0,
      hρ₀ := by norm_num, hϰ := by norm_num }
  have hAdm : M.IsWaveAdmissible := by rw [M.isWaveAdmissible_iff]; norm_num [M]
  have hs := M.one_lt_staticDecayRate hAdm one_ne_zero
  refine ⟨M, hAdm, by rw [M.youngModulus_def]; norm_num [M],
    by rw [M.poissonRatio_def]; norm_num [M], staticImpedance_neg_det_and_not_posDef hAdm ?_⟩
  rw [show M.μe = 1 from rfl, show M.lamE = -3 / 2 from rfl, show M.α = 1 from rfl,
    show M.β = 0 from rfl]
  nlinarith [sq_pos_of_pos (by linarith : 0 < M.staticDecayRate 1 + 1)]

/-- Counterexample in the `E < 0, ν < -1` regime: the medium with `μ_e = 1`, `λ_e = -9/10`,
`α = ξ = β = 1`, `ρ₀ = ϰ = 1` satisfies `IsWaveAdmissible`, `youngModulus < 0`, and
`poissonRatio < -1`, yet `(M.voidImpedanceMatrix 1 0).det.re < 0` and
`¬ (M.voidImpedanceMatrix 1 0).PosDef`. -/
theorem staticImpedance_neg_det_negativeYoung_poissonLtNegOne_counterexample :
    ∃ M : MicroVoidsMedium, M.IsWaveAdmissible ∧ M.youngModulus < 0 ∧ M.poissonRatio < -1 ∧
      (M.voidImpedanceMatrix 1 0).det.re < 0 ∧ ¬ (M.voidImpedanceMatrix 1 0).PosDef := by
  let M : MicroVoidsMedium :=
    { ρ₀ := 1, ϰ := 1, μe := 1, lamE := -9 / 10, α := 1, ξ := 1, β := 1,
      hρ₀ := by norm_num, hϰ := by norm_num }
  have hAdm : M.IsWaveAdmissible := by rw [M.isWaveAdmissible_iff]; norm_num [M]
  have hs := M.one_lt_staticDecayRate hAdm one_ne_zero
  have hs_sq : M.staticDecayRate 1 ^ 2 = 12 / 11 := by
    rw [M.staticDecayRate_sq hAdm one_ne_zero]; norm_num [M]
  have hs_lt : M.staticDecayRate 1 < 11 / 10 := by nlinarith
  refine ⟨M, hAdm, by rw [M.youngModulus_def]; norm_num [M],
    by rw [M.poissonRatio_def]; norm_num [M], staticImpedance_neg_det_and_not_posDef hAdm ?_⟩
  rw [show M.μe = 1 from rfl, show M.lamE = -9 / 10 from rfl, show M.α = 1 from rfl,
    show M.β = 1 from rfl]; nlinarith

/-- Relaxed micromorphic counterexample: an explicit `RelaxedMicromorphicMedium` `R` with positive
micro-scale and curvature moduli whose Cowin–Nunziato reduction `R.toMicroVoids` satisfies
`IsWaveAdmissible`, `youngModulus < 0`, and `poissonRatio < -1`, yet fails static impedance
positivity with `(R.toMicroVoids.voidImpedanceMatrix 1 0).det.re < 0`. -/
theorem relaxedMicromorphic_staticImpedance_neg_det_counterexample :
    ∃ R : RelaxedMicromorphicMedium,
      0 < R.μmicro ∧ 0 < 2 * R.μmicro + 3 * R.lamMicro ∧ 0 < R.a₁ ∧ 0 < R.a₂ ∧ 0 < R.a₃ ∧
      R.toMicroVoids.IsWaveAdmissible ∧ R.toMicroVoids.youngModulus < 0 ∧
      R.toMicroVoids.poissonRatio < -1 ∧
      (R.toMicroVoids.voidImpedanceMatrix 1 0).det.re < 0 ∧
      ¬ (R.toMicroVoids.voidImpedanceMatrix 1 0).PosDef := by
  let R : RelaxedMicromorphicMedium :=
    { ρ₀ := 1, η := 1 / 3, τc := 1, Lc := 1, μe := 1, lamE := -9 / 10,
      μmicro := 13 / 30, lamMicro := 0, a₁ := 1, a₂ := 1 / 2, a₃ := 1,
      hρ₀ := by norm_num, hη := by norm_num, hτc := by norm_num, hLc := by norm_num }
  let M := R.toMicroVoids
  have hAdm : M.IsWaveAdmissible := by
    rw [M.isWaveAdmissible_iff]; norm_num [M, R, R.toMicroVoids_def]
  have hs := M.one_lt_staticDecayRate hAdm one_ne_zero
  have hs_sq : M.staticDecayRate 1 ^ 2 = 58 / 55 := by
    rw [M.staticDecayRate_sq hAdm one_ne_zero]; norm_num [M, R, R.toMicroVoids_def]
  have hs_lt : M.staticDecayRate 1 < 11 / 10 := by nlinarith
  refine ⟨R, by norm_num [R], by norm_num [R], by norm_num [R], by norm_num [R], by norm_num [R],
    hAdm, by rw [M.youngModulus_def]; norm_num [M, R, R.toMicroVoids_def],
    by rw [M.poissonRatio_def]; norm_num [M, R, R.toMicroVoids_def],
    staticImpedance_neg_det_and_not_posDef hAdm ?_⟩
  have hvals : M.μe = 1 ∧ M.lamE = -9 / 10 ∧ M.α = 1 ∧ M.β = 7 / 10 := by
    norm_num [M, R, R.toMicroVoids_def]
  rw [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2]; nlinarith

end Papers.arxiv_2309_16147
end
