module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crampé, Julien Gaboriaud, Loïc
   Poulain d’Andecy, Luc Vinet, "Matrix elements of SO(3) in sl3 representations as bispectral
   multivariate functions", arXiv:2308.12809, https://arxiv.org/abs/2308.12809, DOI:
   https://doi.org/10.1063/5.0173787. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12809.Defs
public import Papers.arxiv_2308_12809.GTBasis
import Papers.arxiv_2308_12809.KrawtchoukRot
import Papers.arxiv_2308_12809.KrawtchoukProps
import Papers.arxiv_2308_12809.RacahRot
import Papers.arxiv_2308_12809.RacahRotProps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General `SO(3)` Matrix Elements in `sl₃` Representations (`arXiv:2308.12809v2`, Section 6)

Formalizes Section 6 of Crampé–Gaboriaud–Poulain d'Andecy–Vinet
(`rotation-su3_v2.tex`, lines 930–1094) under standard Lean axioms:

* Change-of-basis intertwining, weighted orthogonality, and sign-uniqueness of `sigmaMat` for
  the Euler rotation `S = R^z_χ R^y_θ R^z_φ`,
* Explicit double-sum formula (`thm_general_matrix`, Theorem `pr:res`, `eq:new_polynomials`)
  expressing `σ_{Λ', Λ}` in terms of three Krawtchouk and two Racah polynomials with prefactor
  `sigmaMu`,
* Bispectral recurrence (`eq:fonS`) and difference (`eq:fonS2`) relations are formalized in
  `GeneralMatrixBispectral.lean`.
-/

namespace Papers.arxiv_2308_12809

open scoped Matrix BigOperators
open Matrix Finset
open Sl3GTPattern (l11_def l21_def l22_def)
open Sl3Weight (l31_def l32_def l33_def)

public section
noncomputable section

/-! ### Local Helpers -/

private theorem d21_22_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.d21_22 = Λ.k21 + (w.b - Λ.k22) := rfl

private theorem d31_21_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.d31_21 = w.a - Λ.k21 := rfl

private theorem weightedStar_weightedStar (w : Sl3Weight)
    (M : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) :
    weightedStar w (weightedStar w M) = M := by
  ext Λ' Λ
  rw [weightedStar_def, weightedStar_def]
  have h1 := (gtNormSq_pos w Λ').ne'
  have h2 := (gtNormSq_pos w Λ).ne'
  field_simp

private theorem sum_gt_single {w : Sl3Weight} (f : Sl3GTPattern w → ℝ) (M₀ : Sl3GTPattern w)
    (h : ∀ M, f M ≠ 0 → M.k21 = M₀.k21 ∧ M.k22 = M₀.k22 ∧ M.k11 = M₀.k11) :
    ∑ M : Sl3GTPattern w, f M = f M₀ :=
  Finset.sum_eq_single M₀ (fun M _ hne => by
    by_contra hf; obtain ⟨h1, h2, h3⟩ := h M hf; exact hne (Sl3GTPattern.ext h1 h2 h3))
    (fun habs => absurd (Finset.mem_univ M₀) habs)

private theorem ite_t {P : Prop} [Decidable P] (h : P) {x y : ℝ} :
    (if P then x else y) = x := ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem ite_f {P : Prop} [Decidable P] (hn : ¬P) {x y : ℝ} :
    (if P then x else y) = y := ite_eq_right_iff.mpr fun h => absurd h hn

private theorem dite_t {P : Prop} [Decidable P] (h : P) (f : P → ℝ) :
    (if h' : P then f h' else 0) = f h := by split_ifs; rfl

private theorem dite_f {P : Prop} [Decidable P] (hn : ¬P) (f : P → ℝ) :
    (if h' : P then f h' else 0) = 0 := by split_ifs; rfl

/-! ### 1. Change-of-Basis, Weighted Orthogonality, and Uniqueness of `σ` -/

/-- The general matrix `σ = ρ_φ τ⁻¹ ρ_θ τ ρ_χ` is a change-of-basis matrix for the Euler rotation
`S = R^z_χ R^y_θ R^z_φ` (Section 6, eq. `eq:int1`). -/
theorem sigmaMat_isChangeOfBasis (w : Sl3Weight) (χ θ φ : ℝ) :
    IsChangeOfBasis w (eulerRot χ θ φ) (sigmaMat w χ θ φ) := by
  rw [eulerRot_eq_decomp, sigmaMat_def]
  have h1 := isChangeOfBasis_mul (rhoMat_isChangeOfBasis w χ) (tauMat_isChangeOfBasis w)
  have h2 := isChangeOfBasis_mul h1 (rhoMat_isChangeOfBasis w θ)
  have hτi : IsChangeOfBasis w rotT⁻¹ (tauInvMat w) := by
    rw [tauInvMat_eq_weightedStar]
    exact isChangeOfBasis_weightedStar (tauMat_isChangeOfBasis w)
  have h3 := isChangeOfBasis_mul h2 hτi
  have h4 := isChangeOfBasis_mul h3 (rhoMat_isChangeOfBasis w φ)
  simpa only [Matrix.mul_assoc] using h4

/-- The general change-of-basis matrix `σ` is weighted orthogonal with respect to `gtNormSq`. -/
theorem sigmaMat_isWeightedOrthogonal (w : Sl3Weight) (χ θ φ : ℝ) :
    IsWeightedOrthogonal w (sigmaMat w χ θ φ) := by
  rw [isWeightedOrthogonal_iff_weightedStar_mul, sigmaMat_def]
  have hρ : ∀ α : ℝ, weightedStar w (rhoMat w α) * rhoMat w α = 1 := fun α =>
    (isWeightedOrthogonal_iff_weightedStar_mul w (rhoMat w α)).mp
      (rhoMat_isWeightedOrthogonal w α)
  have hτs : weightedStar w (tauMat w) = tauInvMat w := (tauInvMat_eq_weightedStar w).symm
  have hτis : weightedStar w (tauInvMat w) = tauMat w := by
    rw [tauInvMat_eq_weightedStar, weightedStar_weightedStar]
  simp only [weightedStar_mul, hτs, hτis]
  calc _ = weightedStar w (rhoMat w χ) * (tauInvMat w * (weightedStar w (rhoMat w θ) *
          (tauMat w * ((weightedStar w (rhoMat w φ) * rhoMat w φ) * tauInvMat w) *
            rhoMat w θ) * tauMat w) * rhoMat w χ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hρ φ, Matrix.one_mul, tauMat_mul_tauInvMat, Matrix.one_mul, hρ θ, Matrix.one_mul,
          tauInvMat_mul_tauMat, Matrix.one_mul, hρ χ]

/-- Uniqueness up to a global sign: any weighted-orthogonal change-of-basis matrix for
`eulerRot χ θ φ` equals `± sigmaMat w χ θ φ`. -/
theorem sigmaMat_eq_or_neg (w : Sl3Weight) (χ θ φ : ℝ)
    {M : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ}
    (hM : IsChangeOfBasis w (eulerRot χ θ φ) M) (hO : IsWeightedOrthogonal w M) :
    M = sigmaMat w χ θ φ ∨ M = -sigmaMat w χ θ φ :=
  isChangeOfBasis_eq_or_neg (sigmaMat_isChangeOfBasis w χ θ φ)
    (sigmaMat_isWeightedOrthogonal w χ θ φ) hM hO

/-! ### 2. Explicit Double-Sum Formula (Theorem `pr:res`, `eq:new_polynomials`) -/

/-- Normalization prefactor `μ_{Λ', Λ}(ℓ, n)` in Theorem `pr:res` (`eq:new_polynomials`,
lines 961–972), parametrized by exact integer coordinates `ℓN` (`ℓ = λ₃₂ + ℓN`) and
`nZ` (`n = nZ - λ₃₂`). -/
def sigmaMu (w : Sl3Weight) (χ θ φ : ℝ) (Λ' Λ : Sl3GTPattern w) (ℓN : ℕ) (nZ : ℤ) : ℝ :=
  (-1 : ℝ) ^ ((Λ'.k22 : ℤ) + (Λ'.k11 : ℤ) + (ℓN : ℤ) - nZ - (w.a : ℤ)) *
    tFactor w Λ'.k21 Λ'.k22 (nZ + (Λ'.k21 : ℤ)).toNat *
    tFactor w ℓN (nZ + (w.a : ℤ) - (ℓN : ℤ)).toNat
      ((ℓN : ℤ) + (Λ.k21 : ℤ) + (Λ.k22 : ℤ) - (w.a : ℤ)).toNat *
    (((Λ'.d21_22.factorial : ℝ) *
      ((2 * (ℓN : ℤ) - nZ - (w.a : ℤ) + (w.b : ℤ)).toNat.factorial : ℝ) *
      (Λ.d21_22.factorial : ℝ) *
      Real.cos φ ^ Λ'.d21_22 *
      Real.cos θ ^ (2 * (ℓN : ℤ) - nZ - (w.a : ℤ) + (w.b : ℤ)).toNat *
      Real.cos χ ^ Λ.d21_22) /
     (((nZ + (Λ'.k21 : ℤ)).toNat.factorial : ℝ) *
      (Λ'.d21_11.factorial : ℝ) *
      (((ℓN : ℤ) + (Λ.k21 : ℤ) + (Λ.k22 : ℤ) - (w.a : ℤ)).toNat.factorial : ℝ) *
      (((ℓN : ℤ) - nZ + (w.b : ℤ) - (Λ'.k21 : ℤ) - (Λ'.k22 : ℤ)).toNat.factorial : ℝ) *
      (Λ.k11.factorial : ℝ) *
      ((((w.b - Λ.k22 : ℕ) : ℤ) - nZ).toNat.factorial : ℝ))) *
    Real.tan φ ^ (nZ + (Λ'.k21 : ℤ) + (Λ'.k11 : ℤ)).toNat *
    Real.tan θ ^ (2 * (ℓN : ℤ) + (Λ'.k21 : ℤ) + (Λ'.k22 : ℤ) +
      (Λ.k21 : ℤ) + (Λ.k22 : ℤ) - 2 * (w.a : ℤ)).toNat *
    Real.tan χ ^ (nZ + (Λ.k21 : ℤ) + (Λ.k11 : ℤ)).toNat

theorem sigmaMu_def (w : Sl3Weight) (χ θ φ : ℝ) (Λ' Λ : Sl3GTPattern w) (ℓN : ℕ) (nZ : ℤ) :
    sigmaMu w χ θ φ Λ' Λ ℓN nZ =
      (-1 : ℝ) ^ ((Λ'.k22 : ℤ) + (Λ'.k11 : ℤ) + (ℓN : ℤ) - nZ - (w.a : ℤ)) *
        tFactor w Λ'.k21 Λ'.k22 (nZ + (Λ'.k21 : ℤ)).toNat *
        tFactor w ℓN (nZ + (w.a : ℤ) - (ℓN : ℤ)).toNat
          ((ℓN : ℤ) + (Λ.k21 : ℤ) + (Λ.k22 : ℤ) - (w.a : ℤ)).toNat *
        (((Λ'.d21_22.factorial : ℝ) *
          ((2 * (ℓN : ℤ) - nZ - (w.a : ℤ) + (w.b : ℤ)).toNat.factorial : ℝ) *
          (Λ.d21_22.factorial : ℝ) *
          Real.cos φ ^ Λ'.d21_22 *
          Real.cos θ ^ (2 * (ℓN : ℤ) - nZ - (w.a : ℤ) + (w.b : ℤ)).toNat *
          Real.cos χ ^ Λ.d21_22) /
         (((nZ + (Λ'.k21 : ℤ)).toNat.factorial : ℝ) *
          (Λ'.d21_11.factorial : ℝ) *
          (((ℓN : ℤ) + (Λ.k21 : ℤ) + (Λ.k22 : ℤ) - (w.a : ℤ)).toNat.factorial : ℝ) *
          (((ℓN : ℤ) - nZ + (w.b : ℤ) - (Λ'.k21 : ℤ) - (Λ'.k22 : ℤ)).toNat.factorial : ℝ) *
          (Λ.k11.factorial : ℝ) *
          ((((w.b - Λ.k22 : ℕ) : ℤ) - nZ).toNat.factorial : ℝ))) *
        Real.tan φ ^ (nZ + (Λ'.k21 : ℤ) + (Λ'.k11 : ℤ)).toNat *
        Real.tan θ ^ (2 * (ℓN : ℤ) + (Λ'.k21 : ℤ) + (Λ'.k22 : ℤ) +
          (Λ.k21 : ℤ) + (Λ.k22 : ℤ) - 2 * (w.a : ℤ)).toNat *
        Real.tan χ ^ (nZ + (Λ.k21 : ℤ) + (Λ.k11 : ℤ)).toNat := by rfl

private theorem rhoMat_mul_tauInvMat_apply (w : Sl3Weight) (φ : ℝ)
    (Λ' Λ2 : Sl3GTPattern w) :
    (rhoMat w φ * tauInvMat w) Λ' Λ2 =
      if h : Λ'.k21 + Λ'.k22 + Λ2.k21 = Λ2.k11 + w.a ∧
          Λ2.k22 + Λ2.k11 ≥ Λ'.k22 ∧
          Λ2.k22 + Λ2.k11 - Λ'.k22 ≤ Λ'.k21 + (w.b - Λ'.k22) then
        let Λ1 : Sl3GTPattern w :=
          ⟨Λ'.k21, Λ'.k22, Λ2.k22 + Λ2.k11 - Λ'.k22, Λ'.hk21, Λ'.hk22, h.2.2⟩
        rhoMat w φ Λ' Λ1 * tauInvMat w Λ1 Λ2
      else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · let Λ1 : Sl3GTPattern w :=
      ⟨Λ'.k21, Λ'.k22, Λ2.k22 + Λ2.k11 - Λ'.k22, Λ'.hk21, Λ'.hk22, h.2.2⟩
    refine sum_gt_single _ Λ1 fun M hM => ?_
    by_cases hρ : Λ'.k21 = M.k21 ∧ Λ'.k22 = M.k22
    · by_cases hτ : Λ2.k22 + Λ2.k11 = M.k22 + M.k11 ∧ M.k21 + M.k22 + Λ2.k21 = Λ2.k11 + w.a
      · exact ⟨hρ.1.symm, hρ.2.symm, by dsimp [Λ1]; omega⟩
      · exfalso; apply hM; rw [tauInvMat_formula, ite_f hτ, mul_zero]
    · exfalso; apply hM; rw [rhoMat_def, ite_f hρ, zero_mul]
  · refine Finset.sum_eq_zero fun M _ => ?_
    by_cases hρ : Λ'.k21 = M.k21 ∧ Λ'.k22 = M.k22
    · by_cases hτ : Λ2.k22 + Λ2.k11 = M.k22 + M.k11 ∧ M.k21 + M.k22 + Λ2.k21 = Λ2.k11 + w.a
      · exfalso; apply h
        have := M.hk11
        exact ⟨by omega, by omega, by omega⟩
      · rw [tauInvMat_formula, ite_f hτ, mul_zero]
    · rw [rhoMat_def, ite_f hρ, zero_mul]

private theorem tauMat_mul_rhoMat_apply (w : Sl3Weight) (χ : ℝ)
    (Λ3 Λ : Sl3GTPattern w) :
    (tauMat w * rhoMat w χ) Λ3 Λ =
      if h : Λ.k21 + Λ.k22 + Λ3.k21 = Λ3.k11 + w.a ∧
          Λ3.k22 + Λ3.k11 ≥ Λ.k22 ∧
          Λ3.k22 + Λ3.k11 - Λ.k22 ≤ Λ.k21 + (w.b - Λ.k22) then
        let Λ4 : Sl3GTPattern w :=
          ⟨Λ.k21, Λ.k22, Λ3.k22 + Λ3.k11 - Λ.k22, Λ.hk21, Λ.hk22, h.2.2⟩
        tauMat w Λ3 Λ4 * rhoMat w χ Λ4 Λ
      else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · let Λ4 : Sl3GTPattern w :=
      ⟨Λ.k21, Λ.k22, Λ3.k22 + Λ3.k11 - Λ.k22, Λ.hk21, Λ.hk22, h.2.2⟩
    refine sum_gt_single _ Λ4 fun M hM => ?_
    by_cases hρ : M.k21 = Λ.k21 ∧ M.k22 = Λ.k22
    · by_cases hτ : Λ3.k22 + Λ3.k11 = M.k22 + M.k11 ∧ M.k21 + M.k22 + Λ3.k21 = Λ3.k11 + w.a
      · exact ⟨hρ.1, hρ.2, by dsimp [Λ4]; omega⟩
      · exfalso; apply hM; rw [tauMat_def, ite_f hτ, zero_mul]
    · exfalso; apply hM; rw [rhoMat_def, ite_f hρ, mul_zero]
  · refine Finset.sum_eq_zero fun M _ => ?_
    by_cases hρ : M.k21 = Λ.k21 ∧ M.k22 = Λ.k22
    · by_cases hτ : Λ3.k22 + Λ3.k11 = M.k22 + M.k11 ∧ M.k21 + M.k22 + Λ3.k21 = Λ3.k11 + w.a
      · exfalso; apply h
        have := M.hk11
        exact ⟨by omega, by omega, by omega⟩
      · rw [tauMat_def, ite_f hτ, zero_mul]
    · rw [rhoMat_def, ite_f hρ, mul_zero]

private theorem sigmaMat_eq_sum_Λ2 (w : Sl3Weight) (χ θ φ : ℝ) (Λ' Λ : Sl3GTPattern w) :
    sigmaMat w χ θ φ Λ' Λ =
      ∑ Λ2 : Sl3GTPattern w,
        if h : Λ'.k21 + Λ'.k22 + Λ2.k21 = Λ2.k11 + w.a ∧
            Λ2.k22 + Λ2.k11 ≥ Λ'.k22 ∧
            Λ2.k22 + Λ2.k11 - Λ'.k22 ≤ Λ'.k21 + (w.b - Λ'.k22) ∧
            Λ.k21 + Λ.k22 + Λ2.k21 ≥ w.a ∧
            Λ.k21 + Λ.k22 + Λ2.k21 - w.a ≤ Λ2.k21 + (w.b - Λ2.k22) ∧
            Λ2.k22 + (Λ.k21 + Λ.k22 + Λ2.k21 - w.a) ≥ Λ.k22 ∧
            Λ2.k22 + (Λ.k21 + Λ.k22 + Λ2.k21 - w.a) - Λ.k22 ≤ Λ.k21 + (w.b - Λ.k22) then
          let Λ1 : Sl3GTPattern w :=
            ⟨Λ'.k21, Λ'.k22, Λ2.k22 + Λ2.k11 - Λ'.k22, Λ'.hk21, Λ'.hk22, h.2.2.1⟩
          let Λ3 : Sl3GTPattern w :=
            ⟨Λ2.k21, Λ2.k22, Λ.k21 + Λ.k22 + Λ2.k21 - w.a, Λ2.hk21, Λ2.hk22, h.2.2.2.2.1⟩
          let Λ4 : Sl3GTPattern w :=
            ⟨Λ.k21, Λ.k22, Λ3.k22 + Λ3.k11 - Λ.k22, Λ.hk21, Λ.hk22, h.2.2.2.2.2.2⟩
          rhoMat w φ Λ' Λ1 * tauInvMat w Λ1 Λ2 * rhoMat w θ Λ2 Λ3 *
            tauMat w Λ3 Λ4 * rhoMat w χ Λ4 Λ
        else 0 := by
  have hassoc : sigmaMat w χ θ φ =
      ((rhoMat w φ * tauInvMat w) * rhoMat w θ) * (tauMat w * rhoMat w χ) := by
    rw [sigmaMat_def]; simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply]
  have h1 : ∀ Λ3 : Sl3GTPattern w,
      ((rhoMat w φ * tauInvMat w) * rhoMat w θ) Λ' Λ3 * (tauMat w * rhoMat w χ) Λ3 Λ =
        ∑ Λ2 : Sl3GTPattern w,
          (rhoMat w φ * tauInvMat w) Λ' Λ2 * rhoMat w θ Λ2 Λ3 *
            (tauMat w * rhoMat w χ) Λ3 Λ := fun Λ3 => by
    rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun Λ3 _ => h1 Λ3, Finset.sum_comm]
  refine Finset.sum_congr rfl fun Λ2 _ => ?_
  rw [rhoMat_mul_tauInvMat_apply]
  by_cases hA : Λ'.k21 + Λ'.k22 + Λ2.k21 = Λ2.k11 + w.a ∧
      Λ2.k22 + Λ2.k11 ≥ Λ'.k22 ∧
      Λ2.k22 + Λ2.k11 - Λ'.k22 ≤ Λ'.k21 + (w.b - Λ'.k22)
  · simp only [hA, true_and, ↓reduceDIte]
    by_cases hB : Λ.k21 + Λ.k22 + Λ2.k21 ≥ w.a ∧
        Λ.k21 + Λ.k22 + Λ2.k21 - w.a ≤ Λ2.k21 + (w.b - Λ2.k22) ∧
        Λ2.k22 + (Λ.k21 + Λ.k22 + Λ2.k21 - w.a) ≥ Λ.k22 ∧
        Λ2.k22 + (Λ.k21 + Λ.k22 + Λ2.k21 - w.a) - Λ.k22 ≤ Λ.k21 + (w.b - Λ.k22)
    · rw [dite_t hB]
      let Λ3 : Sl3GTPattern w :=
        ⟨Λ2.k21, Λ2.k22, Λ.k21 + Λ.k22 + Λ2.k21 - w.a, Λ2.hk21, Λ2.hk22, hB.2.1⟩
      rw [sum_gt_single _ Λ3]
      · rw [tauMat_mul_rhoMat_apply]
        have hC : Λ.k21 + Λ.k22 + Λ3.k21 = Λ3.k11 + w.a ∧
            Λ3.k22 + Λ3.k11 ≥ Λ.k22 ∧
            Λ3.k22 + Λ3.k11 - Λ.k22 ≤ Λ.k21 + (w.b - Λ.k22) :=
          ⟨by dsimp [Λ3]; omega, hB.2.2.1, hB.2.2.2⟩
        rw [dite_t hC]; ring
      · intro M hM
        by_cases hρ : Λ2.k21 = M.k21 ∧ Λ2.k22 = M.k22
        · rw [tauMat_mul_rhoMat_apply] at hM
          split_ifs at hM with hM'
          · exact ⟨hρ.1.symm, hρ.2.symm, by dsimp [Λ3]; omega⟩
          · simp at hM
        · exfalso; apply hM; rw [rhoMat_def w θ Λ2 M, ite_f hρ]; ring
    · rw [dite_f hB]
      refine Finset.sum_eq_zero fun M _ => ?_
      by_cases hρ : Λ2.k21 = M.k21 ∧ Λ2.k22 = M.k22
      · rw [tauMat_mul_rhoMat_apply]
        split_ifs with hM'
        · exfalso; apply hB; have := M.hk11
          refine ⟨by omega, by omega, by omega, by omega⟩
        · ring
      · rw [rhoMat_def w θ Λ2 M, ite_f hρ]; ring
  · rw [dite_f hA]
    have hneg : ¬(Λ'.k21 + Λ'.k22 + Λ2.k21 = Λ2.k11 + w.a ∧
        Λ2.k22 + Λ2.k11 ≥ Λ'.k22 ∧
        Λ2.k22 + Λ2.k11 - Λ'.k22 ≤ Λ'.k21 + (w.b - Λ'.k22) ∧
        Λ.k21 + Λ.k22 + Λ2.k21 ≥ w.a ∧
        Λ.k21 + Λ.k22 + Λ2.k21 - w.a ≤ Λ2.k21 + (w.b - Λ2.k22) ∧
        Λ2.k22 + (Λ.k21 + Λ.k22 + Λ2.k21 - w.a) ≥ Λ.k22 ∧
        Λ2.k22 + (Λ.k21 + Λ.k22 + Λ2.k21 - w.a) - Λ.k22 ≤ Λ.k21 + (w.b - Λ.k22)) :=
      fun hc => hA ⟨hc.1, hc.2.1, hc.2.2.1⟩
    rw [dite_f hneg]
    simp

private theorem sigmaMat_prod_rearrange
    (s1 s2 s3 s4 s5 a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 d4 d5 d6
      t1 t2 k1 r1 k2 r2 k3 : ℝ) :
    (s1 * (a1 * b1 * c1 / (d1 * d2)) * k1) *
      (t1 * s2 * r1) *
      (s3 * (a2 * b2 * c2 / (d3 * d4)) * k2) *
      (t2 * s4 * r2) *
      (s5 * (a3 * b3 * c3 / (d5 * d6)) * k3) =
    ((s1 * s2 * s3 * s4 * s5) * t1 * t2 *
      ((a1 * a2 * a3 * c1 * c2 * c3) / (d1 * d2 * d3 * d4 * d5 * d6)) *
      b1 * b2 * b3) * k1 * r1 * k2 * r2 * k3 := by
  ring

private theorem sigmaMat_term_eq (w : Sl3Weight) (χ θ φ : ℝ)
    (hsφ : Real.sin φ ≠ 0) (hcφ : Real.cos φ ≠ 0)
    (hsθ : Real.sin θ ≠ 0) (hcθ : Real.cos θ ≠ 0)
    (hsχ : Real.sin χ ≠ 0) (hcχ : Real.cos χ ≠ 0)
    (Λ' Λ Λ1 Λ2 Λ3 Λ4 : Sl3GTPattern w) (nZ : ℤ) (ℓN : ℕ)
    (h1 : Λ1.k21 = Λ'.k21 ∧ Λ1.k22 = Λ'.k22 ∧ (Λ1.k11 : ℤ) = nZ + Λ'.k21)
    (h2 : Λ2.k21 = ℓN ∧ (Λ2.k22 : ℤ) = nZ + w.a - ℓN ∧
      (Λ2.k11 : ℤ) = ℓN + Λ'.k21 + Λ'.k22 - w.a)
    (h3 : Λ3.k21 = ℓN ∧ (Λ3.k22 : ℤ) = nZ + w.a - ℓN ∧
      (Λ3.k11 : ℤ) = ℓN + Λ.k21 + Λ.k22 - w.a)
    (h4 : Λ4.k21 = Λ.k21 ∧ Λ4.k22 = Λ.k22 ∧ (Λ4.k11 : ℤ) = nZ + Λ.k21) :
    rhoMat w φ Λ' Λ1 * tauInvMat w Λ1 Λ2 * rhoMat w θ Λ2 Λ3 *
        tauMat w Λ3 Λ4 * rhoMat w χ Λ4 Λ =
      let n : ℝ := (nZ : ℝ) - w.l32
      sigmaMu w χ θ φ Λ' Λ ℓN nZ *
        krawtchouk (nZ + (Λ'.k21 : ℤ)) (Λ'.k11 : ℤ) (Real.sin φ ^ 2) Λ'.d21_22 *
        racahTilde (Λ'.d31_21 : ℤ) ((w.a : ℤ) - (ℓN : ℤ))
          (w.l32 - w.l31 - 1) (Λ'.l21 + Λ'.l22 + w.l33 - 1)
          (n + Λ'.l21 + Λ'.l22 - w.l31 - 1) (-Λ'.l21 - Λ'.l22 - w.l31 - 1) *
        krawtchouk ((ℓN : ℤ) + (Λ.k21 : ℤ) + (Λ.k22 : ℤ) - (w.a : ℤ))
          ((ℓN : ℤ) + (Λ'.k21 : ℤ) + (Λ'.k22 : ℤ) - (w.a : ℤ))
          (Real.sin θ ^ 2) (2 * (ℓN : ℤ) - nZ - (w.a : ℤ) + (w.b : ℤ)).toNat *
        racahTilde (Λ.d31_21 : ℤ) ((w.a : ℤ) - (ℓN : ℤ))
          (w.l32 - w.l31 - 1) (Λ.l21 + Λ.l22 + w.l33 - 1)
          (n + Λ.l21 + Λ.l22 - w.l31 - 1) (-Λ.l21 - Λ.l22 - w.l31 - 1) *
        krawtchouk (Λ.k11 : ℤ) (nZ + (Λ.k21 : ℤ)) (Real.sin χ ^ 2) Λ.d21_22 := by
  dsimp only
  have h1c : Λ'.k21 = Λ1.k21 ∧ Λ'.k22 = Λ1.k22 := ⟨h1.1.symm, h1.2.1.symm⟩
  have hτ1 : Λ2.k22 + Λ2.k11 = Λ1.k22 + Λ1.k11 ∧ Λ1.k21 + Λ1.k22 + Λ2.k21 = Λ2.k11 + w.a := by
    omega
  have hθc : Λ2.k21 = Λ3.k21 ∧ Λ2.k22 = Λ3.k22 := by omega
  have hτ2 : Λ3.k22 + Λ3.k11 = Λ4.k22 + Λ4.k11 ∧ Λ4.k21 + Λ4.k22 + Λ3.k21 = Λ3.k11 + w.a := by
    omega
  have h4c : Λ4.k21 = Λ.k21 ∧ Λ4.k22 = Λ.k22 := ⟨h4.1, h4.2.1⟩
  rw [rhoMat_eq_krawtchouk w φ hsφ hcφ, ite_t h1c,
    tauInvMat_formula, ite_t hτ1,
    rhoMat_eq_krawtchouk w θ hsθ hcθ, ite_t hθc,
    tauMat_def, ite_t hτ2,
    rhoMat_eq_krawtchouk w χ hsχ hcχ, ite_t h4c, sigmaMu_def]
  have hd1 : Λ1.d21_22 = Λ'.d21_22 := by simp [d21_22_eq, h1.1, h1.2.1]
  have hd3 : Λ3.d21_22 = (2 * (ℓN : ℤ) - nZ - (w.a : ℤ) + (w.b : ℤ)).toNat := by
    have := Λ3.hk22; simp only [d21_22_eq]; omega
  have hd11' : Λ'.d21_22 - Λ'.k11 = Λ'.d21_11 := rfl
  have hk11_1 : Λ1.k11 = (nZ + (Λ'.k21 : ℤ)).toNat := by omega
  have hk22_3 : Λ3.k22 = (nZ + (w.a : ℤ) - (ℓN : ℤ)).toNat := by omega
  have hk11_3 : Λ3.k11 = ((ℓN : ℤ) + (Λ.k21 : ℤ) + (Λ.k22 : ℤ) - (w.a : ℤ)).toNat := by omega
  have hd_sub2 : Λ3.d21_22 - Λ2.k11 =
      ((ℓN : ℤ) - nZ + (w.b : ℤ) - (Λ'.k21 : ℤ) - (Λ'.k22 : ℤ)).toNat := by
    have := Λ3.hk22; have := Λ2.hk11; simp only [d21_22_eq] at *; omega
  have hd_sub4 : Λ.d21_22 - Λ4.k11 = (((w.b - Λ.k22 : ℕ) : ℤ) - nZ).toNat := by
    have := Λ.hk22; have := Λ4.hk11; simp only [d21_22_eq] at *; omega
  have htanφ : Λ'.k11 + Λ1.k11 = (nZ + (Λ'.k21 : ℤ) + (Λ'.k11 : ℤ)).toNat := by omega
  have htanθ : Λ2.k11 + Λ3.k11 = (2 * (ℓN : ℤ) + (Λ'.k21 : ℤ) + (Λ'.k22 : ℤ) +
      (Λ.k21 : ℤ) + (Λ.k22 : ℤ) - 2 * (w.a : ℤ)).toNat := by omega
  have htanχ : Λ4.k11 + Λ.k11 = (nZ + (Λ.k21 : ℤ) + (Λ.k11 : ℤ)).toNat := by omega
  have hd31_1 : (Λ1.d31_21 : ℤ) = (Λ'.d31_21 : ℤ) := by simp [d31_21_eq, h1.1]
  have hd31_2 : (Λ2.d31_21 : ℤ) = (w.a : ℤ) - (ℓN : ℤ) := by
    have := Λ2.hk21; simp only [d31_21_eq] at *; omega
  have hd31_3 : (Λ3.d31_21 : ℤ) = (w.a : ℤ) - (ℓN : ℤ) := by
    have := Λ3.hk21; simp only [d31_21_eq] at *; omega
  have hd31_4 : (Λ4.d31_21 : ℤ) = (Λ.d31_21 : ℤ) := by simp [d31_21_eq, h4.1]
  have hl1_21 : Λ1.l21 = Λ'.l21 := by simp [l21_def, h1.1]
  have hl1_22 : Λ1.l22 = Λ'.l22 := by simp [l22_def, h1.2.1]
  have hl4_21 : Λ4.l21 = Λ.l21 := by simp [l21_def, h4.1]
  have hl4_22 : Λ4.l22 = Λ.l22 := by simp [l22_def, h4.2.1]
  have hl1_11 : Λ1.l11 = ((nZ : ℝ) - w.l32) + Λ'.l21 + Λ'.l22 := by
    have hc : (Λ1.k11 : ℝ) = (nZ : ℝ) + (Λ'.k21 : ℝ) := by exact_mod_cast h1.2.2
    simp only [l11_def, l21_def, l22_def, h1.2.1]; linarith
  have hl4_11 : Λ4.l11 = ((nZ : ℝ) - w.l32) + Λ.l21 + Λ.l22 := by
    have hc : (Λ4.k11 : ℝ) = (nZ : ℝ) + (Λ.k21 : ℝ) := by exact_mod_cast h4.2.2
    simp only [l11_def, l21_def, l22_def, h4.2.1]; linarith
  have hsign : (-1 : ℝ) ^ Λ'.k11 *
      (-1 : ℝ) ^ ((Λ2.k22 : ℤ) - (Λ1.k21 : ℤ) - (w.b : ℤ)) *
      (-1 : ℝ) ^ Λ2.k11 *
      (-1 : ℝ) ^ ((Λ3.k22 : ℤ) - (Λ4.k21 : ℤ) - (w.b : ℤ)) *
      (-1 : ℝ) ^ Λ4.k11 =
      (-1 : ℝ) ^ ((Λ'.k22 : ℤ) + (Λ'.k11 : ℤ) + (ℓN : ℤ) - nZ - (w.a : ℤ)) := by
    have hne : (-1 : ℝ) ≠ 0 := by norm_num
    simp only [← zpow_natCast (-1 : ℝ)]
    rw [← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne]
    have hexp :
        (Λ'.k11 : ℤ) + ((Λ2.k22 : ℤ) - (Λ1.k21 : ℤ) - (w.b : ℤ)) + (Λ2.k11 : ℤ) +
          ((Λ3.k22 : ℤ) - (Λ4.k21 : ℤ) - (w.b : ℤ)) + (Λ4.k11 : ℤ) =
        ((Λ'.k22 : ℤ) + (Λ'.k11 : ℤ) + (ℓN : ℤ) - nZ - (w.a : ℤ)) +
          2 * ((w.a : ℤ) - (w.b : ℤ) - (ℓN : ℤ) + 2 * nZ) := by omega
    rw [hexp, zpow_add₀ hne, _root_.zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num,
      _root_.one_zpow, mul_one]
  rw [sigmaMat_prod_rearrange, hsign, hd1, hd11', hd_sub2, hd3, hd_sub4, htanφ, htanθ, htanχ,
    hd31_1, hd31_2, hd31_3, hd31_4, hl1_21, hl1_22, hl1_11, hl4_21, hl4_22, hl4_11,
    h1.1, h1.2.1, h1.2.2, h2.2.2, h3.1, h3.2.2, h4.2.2,
    hk11_1, hk22_3, hk11_3,
    show -(Λ'.l21 + Λ'.l22) - w.l31 - 1 = -Λ'.l21 - Λ'.l22 - w.l31 - 1 by ring,
    show -(Λ.l21 + Λ.l22) - w.l31 - 1 = -Λ.l21 - Λ.l22 - w.l31 - 1 by ring]

/-- Theorem `pr:res` (`eq:new_polynomials`, `rotation-su3_v2.tex`, lines 934–986): explicit
double-sum representation of the general `SO(3)` change-of-basis matrix element `σ_{Λ', Λ}`
as a bilinear combination of three univariate Krawtchouk polynomials and two Racah polynomials. -/
theorem thm_general_matrix (w : Sl3Weight) (χ θ φ : ℝ)
    (hsφ : Real.sin φ ≠ 0) (hcφ : Real.cos φ ≠ 0)
    (hsθ : Real.sin θ ≠ 0) (hcθ : Real.cos θ ≠ 0)
    (hsχ : Real.sin χ ≠ 0) (hcχ : Real.cos χ ≠ 0)
    (Λ' Λ : Sl3GTPattern w) :
    sigmaMat w χ θ φ Λ' Λ =
      ∑ nZ ∈ Finset.Icc (max (-(Λ.k21 : ℤ)) (-(Λ'.k21 : ℤ)))
          (min ((w.b - Λ.k22 : ℕ) : ℤ) ((w.b - Λ'.k22 : ℕ) : ℤ)),
        ∑ ℓN ∈ Finset.Icc
            (max (max (max (0 : ℤ) (nZ + (w.a : ℤ) - (w.b : ℤ)))
              (max ((w.a : ℤ) - (Λ.k21 : ℤ) - (Λ.k22 : ℤ))
                (nZ - (w.b : ℤ) + (Λ.k21 : ℤ) + (Λ.k22 : ℤ))))
              (max ((w.a : ℤ) - (Λ'.k21 : ℤ) - (Λ'.k22 : ℤ))
                (nZ - (w.b : ℤ) + (Λ'.k21 : ℤ) + (Λ'.k22 : ℤ)))).toNat
            (min (w.a : ℤ) (nZ + (w.a : ℤ))).toNat,
          let n : ℝ := (nZ : ℝ) - w.l32
          sigmaMu w χ θ φ Λ' Λ ℓN nZ *
            krawtchouk (nZ + (Λ'.k21 : ℤ)) (Λ'.k11 : ℤ) (Real.sin φ ^ 2) Λ'.d21_22 *
            racahTilde (Λ'.d31_21 : ℤ) ((w.a : ℤ) - (ℓN : ℤ))
              (w.l32 - w.l31 - 1) (Λ'.l21 + Λ'.l22 + w.l33 - 1)
              (n + Λ'.l21 + Λ'.l22 - w.l31 - 1) (-Λ'.l21 - Λ'.l22 - w.l31 - 1) *
            krawtchouk ((ℓN : ℤ) + (Λ.k21 : ℤ) + (Λ.k22 : ℤ) - (w.a : ℤ))
              ((ℓN : ℤ) + (Λ'.k21 : ℤ) + (Λ'.k22 : ℤ) - (w.a : ℤ))
              (Real.sin θ ^ 2) (2 * (ℓN : ℤ) - nZ - (w.a : ℤ) + (w.b : ℤ)).toNat *
            racahTilde (Λ.d31_21 : ℤ) ((w.a : ℤ) - (ℓN : ℤ))
              (w.l32 - w.l31 - 1) (Λ.l21 + Λ.l22 + w.l33 - 1)
              (n + Λ.l21 + Λ.l22 - w.l31 - 1) (-Λ.l21 - Λ.l22 - w.l31 - 1) *
            krawtchouk (Λ.k11 : ℤ) (nZ + (Λ.k21 : ℤ)) (Real.sin χ ^ 2) Λ.d21_22 := by
  rw [sigmaMat_eq_sum_Λ2]
  set sN : Finset ℤ := Finset.Icc (max (-(Λ.k21 : ℤ)) (-(Λ'.k21 : ℤ)))
    (min ((w.b - Λ.k22 : ℕ) : ℤ) ((w.b - Λ'.k22 : ℕ) : ℤ))
  set sL : ℤ → Finset ℕ := fun nZ => Finset.Icc
    (max (max (max (0 : ℤ) (nZ + (w.a : ℤ) - (w.b : ℤ)))
      (max ((w.a : ℤ) - (Λ.k21 : ℤ) - (Λ.k22 : ℤ))
        (nZ - (w.b : ℤ) + (Λ.k21 : ℤ) + (Λ.k22 : ℤ))))
      (max ((w.a : ℤ) - (Λ'.k21 : ℤ) - (Λ'.k22 : ℤ))
        (nZ - (w.b : ℤ) + (Λ'.k21 : ℤ) + (Λ'.k22 : ℤ)))).toNat
    (min (w.a : ℤ) (nZ + (w.a : ℤ))).toNat
  set P : Sl3GTPattern w → Prop := fun Λ2 =>
    Λ'.k21 + Λ'.k22 + Λ2.k21 = Λ2.k11 + w.a ∧
    Λ2.k22 + Λ2.k11 ≥ Λ'.k22 ∧
    Λ2.k22 + Λ2.k11 - Λ'.k22 ≤ Λ'.k21 + (w.b - Λ'.k22) ∧
    Λ.k21 + Λ.k22 + Λ2.k21 ≥ w.a ∧
    Λ.k21 + Λ.k22 + Λ2.k21 - w.a ≤ Λ2.k21 + (w.b - Λ2.k22) ∧
    Λ2.k22 + (Λ.k21 + Λ.k22 + Λ2.k21 - w.a) ≥ Λ.k22 ∧
    Λ2.k22 + (Λ.k21 + Λ.k22 + Λ2.k21 - w.a) - Λ.k22 ≤ Λ.k21 + (w.b - Λ.k22)
  rw [← Finset.sum_subset (Finset.filter_subset (p := P) Finset.univ)
      (fun Λ2 _ hnot => dite_f (fun hc => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)) _)]
  rw [show (∑ nZ ∈ sN, ∑ ℓN ∈ sL nZ, _) = ∑ p ∈ sN.sigma sL, _ from Finset.sum_sigma' sN sL _]
  refine Finset.sum_bij (fun Λ2 _ => (⟨(Λ2.k21 : ℤ) + (Λ2.k22 : ℤ) - (w.a : ℤ), Λ2.k21⟩ :
      Σ _ : ℤ, ℕ)) ?_ ?_ ?_ ?_
  · intro Λ2 hΛ2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hΛ2
    have := Λ2.hk21; have := Λ2.hk22; have := Λ2.hk11
    have := Λ.hk21; have := Λ.hk22; have := Λ'.hk21; have := Λ'.hk22
    simp only [Finset.mem_sigma, sN, sL, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · intro a ha b hb heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at ha hb
    have h1 : (a.k21 : ℤ) + (a.k22 : ℤ) - (w.a : ℤ) = (b.k21 : ℤ) + (b.k22 : ℤ) - (w.a : ℤ) :=
      congrArg Sigma.fst heq
    have h2 : a.k21 = b.k21 := by simpa using congrArg Sigma.snd heq
    ext <;> omega
  · rintro ⟨nZ, ℓN⟩ hp
    simp only [Finset.mem_sigma, sN, sL, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hnLo, hnHi⟩, hℓLo, hℓHi⟩
    have := Λ.hk21; have := Λ.hk22; have := Λ'.hk21; have := Λ'.hk22
    have hn1 : -(Λ.k21 : ℤ) ≤ nZ := le_trans (le_max_left _ _) hnLo
    have hn2 : -(Λ'.k21 : ℤ) ≤ nZ := le_trans (le_max_right _ _) hnLo
    have hn3 : nZ ≤ ((w.b - Λ.k22 : ℕ) : ℤ) := le_trans hnHi (min_le_left _ _)
    have hn4 : nZ ≤ ((w.b - Λ'.k22 : ℕ) : ℤ) := le_trans hnHi (min_le_right _ _)
    have hℓLoZ : max (max (max (0 : ℤ) (nZ + (w.a : ℤ) - (w.b : ℤ)))
        (max ((w.a : ℤ) - (Λ.k21 : ℤ) - (Λ.k22 : ℤ))
          (nZ - (w.b : ℤ) + (Λ.k21 : ℤ) + (Λ.k22 : ℤ))))
        (max ((w.a : ℤ) - (Λ'.k21 : ℤ) - (Λ'.k22 : ℤ))
          (nZ - (w.b : ℤ) + (Λ'.k21 : ℤ) + (Λ'.k22 : ℤ))) ≤ (ℓN : ℤ) :=
      Int.toNat_le.mp hℓLo
    have hℓHiZ : (ℓN : ℤ) ≤ min (w.a : ℤ) (nZ + (w.a : ℤ)) := by
      have hpos : 0 ≤ min (w.a : ℤ) (nZ + (w.a : ℤ)) := le_min (by omega) (by omega)
      have := Int.ofNat_le.mpr hℓHi
      rwa [Int.toNat_of_nonneg hpos] at this
    have hℓ1 : nZ + (w.a : ℤ) - (w.b : ℤ) ≤ (ℓN : ℤ) :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hℓLoZ
    have hℓ2 : (w.a : ℤ) - (Λ.k21 : ℤ) - (Λ.k22 : ℤ) ≤ (ℓN : ℤ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hℓLoZ
    have hℓ3 : nZ - (w.b : ℤ) + (Λ.k21 : ℤ) + (Λ.k22 : ℤ) ≤ (ℓN : ℤ) :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hℓLoZ
    have hℓ4 : (w.a : ℤ) - (Λ'.k21 : ℤ) - (Λ'.k22 : ℤ) ≤ (ℓN : ℤ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓLoZ
    have hℓ5 : nZ - (w.b : ℤ) + (Λ'.k21 : ℤ) + (Λ'.k22 : ℤ) ≤ (ℓN : ℤ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓLoZ
    have hℓ6 : (ℓN : ℤ) ≤ (w.a : ℤ) := le_trans hℓHiZ (min_le_left _ _)
    have hℓ7 : (ℓN : ℤ) ≤ nZ + (w.a : ℤ) := le_trans hℓHiZ (min_le_right _ _)
    clear hnLo hnHi hℓLo hℓHi hℓLoZ hℓHiZ
    set k22_2 : ℕ := (nZ + (w.a : ℤ) - (ℓN : ℤ)).toNat
    set k11_2 : ℕ := ((ℓN : ℤ) + (Λ'.k21 : ℤ) + (Λ'.k22 : ℤ) - (w.a : ℤ)).toNat
    have hk22_2 : (k22_2 : ℤ) = nZ + (w.a : ℤ) - (ℓN : ℤ) := Int.toNat_of_nonneg (by omega)
    have hk11_2 : (k11_2 : ℤ) = (ℓN : ℤ) + (Λ'.k21 : ℤ) + (Λ'.k22 : ℤ) - (w.a : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    let Λ2 : Sl3GTPattern w := ⟨ℓN, k22_2, k11_2, by omega, by omega, by omega⟩
    refine ⟨Λ2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Λ2]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact Sigma.ext (by dsimp [Λ2]; omega) HEq.rfl
  · intro Λ2 hΛ2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hΛ2
    rw [dite_t hΛ2]
    set nZ : ℤ := (Λ2.k21 : ℤ) + (Λ2.k22 : ℤ) - (w.a : ℤ)
    set ℓN : ℕ := Λ2.k21
    have := Λ2.hk21; have := Λ2.hk22; have := Λ2.hk11
    have := Λ.hk21; have := Λ.hk22; have := Λ'.hk21; have := Λ'.hk22
    let Λ1 : Sl3GTPattern w :=
      ⟨Λ'.k21, Λ'.k22, Λ2.k22 + Λ2.k11 - Λ'.k22, Λ'.hk21, Λ'.hk22, hΛ2.2.2.1⟩
    let Λ3 : Sl3GTPattern w :=
      ⟨Λ2.k21, Λ2.k22, Λ.k21 + Λ.k22 + Λ2.k21 - w.a, Λ2.hk21, Λ2.hk22, hΛ2.2.2.2.2.1⟩
    let Λ4 : Sl3GTPattern w :=
      ⟨Λ.k21, Λ.k22, Λ3.k22 + Λ3.k11 - Λ.k22, Λ.hk21, Λ.hk22, hΛ2.2.2.2.2.2.2⟩
    exact sigmaMat_term_eq w χ θ φ hsφ hcφ hsθ hcθ hsχ hcχ Λ' Λ Λ1 Λ2 Λ3 Λ4 nZ ℓN
      ⟨rfl, rfl, by dsimp [Λ1, nZ]; omega⟩
      ⟨rfl, by dsimp [nZ, ℓN]; omega, by dsimp [ℓN]; omega⟩
      ⟨rfl, by dsimp [Λ3, nZ, ℓN]; omega, by dsimp [Λ3, ℓN]; omega⟩
      ⟨rfl, rfl, by dsimp [Λ4, Λ3, nZ]; omega⟩

end
end

end Papers.arxiv_2308_12809
