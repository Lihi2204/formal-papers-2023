module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripides Georgiades, Michael J. S. Lowe,
   Richard V. Craster, "Computing leaky Lamb waves for waveguides between elastic half-spaces
   using spectral collocation", arXiv:2306.10064 (v2), https://arxiv.org/abs/2306.10064v2, DOI:
   https://doi.org/10.1121/10.0024467. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.QuadraticPencil
public import Papers.arxiv_2306_10064.InterfaceConditions
public import Papers.arxiv_2306_10064.RadiationAndComplexPath

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Spectral Collocation Discretized Operators and Merged `6N × 6N` Quadratic Matrix Pencil

Discretized half-space Helmholtz operators with natural vanishing at the infinite Chebyshev
endpoints, six-slot collocation state space, merged `6N × 6N` spectral collocation quadratic
eigenvalue pencil `(k_x^2 L_2 + k_x L_1 + L_0) u = 0` incorporating all eight waveguide–half-space
interface continuity rows and the four Dirichlet zero boundary rows at infinity, exact row-by-row
equivalence, equivalence between Dirichlet zero rows and unreplaced Helmholtz infinity rows for
non-bulk `k_x`, and exact `±k_x` phase-velocity mode pairing symmetry under standard Lean axioms.

## Main declarations

- `halfSpaceShearCollocMatrix`, `halfSpaceLongCollocMatrix`,
  `halfSpaceShearCollocMatrix_right_last_eq_zero`, `halfSpaceLongCollocMatrix_right_last_eq_zero`,
  `halfSpaceShearCollocMatrix_left_zero_eq_zero`, `halfSpaceLongCollocMatrix_left_zero_eq_zero`.
- `CollocationSlot`, `collocSlice`, `ExteriorPathScalings`, `scmL₂`, `scmL₁`, `scmL₀`.
- `IsScmGoverningCollocation`, `IsScmInterfaceAt`, `IsScmInfinityDirichlet`,
  `IsScmHelmholtzAtInfinity`, `isScmInfinityDirichlet_iff_isScmHelmholtzAtInfinity`,
  `scmQuadPencil_mulVec_eq_zero_iff`, `scmQuadPencil_infinity_nodes_eq_zero`.
- `scmParitySign`, `scmParityVec`, `scmQuadPencil_mulVec_neg_kx_parity`,
  `scmQuadPencil_mulVec_eq_zero_neg_iff`, `exists_mulVec_eq_zero_scmQuadPencil_neg_iff`,
  `phaseVelocity_neg`, `isSandwichedBVP_neg_kx_iff`.

## Source correspondence

Corresponds to `ManuscriptArxiv.tex` (`arXiv:2306.10064v2`),
Section 3.1 (lines 282–298, ,
) and Section 4 (lines 327–362).
-/

public section

namespace Papers.arxiv_2306_10064

open Polynomial.Chebyshev
open scoped Matrix

/-! ### Discretized Half-Space Helmholtz Operators and Natural Vanishing at Infinity -/

/-- Discretized `N × N` half-space shear Helmholtz matrix `ρ ω^2 I - k_x^2 μ I + μ D^{(2)}`. -/
noncomputable def halfSpaceShearCollocMatrix {N : ℕ} (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    (D2 : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((m.rho * omega ^ 2 : ℝ) : ℂ) • 1 - kx ^ 2 • ((m.mu : ℂ) • 1) + (m.mu : ℂ) • D2
/-- Definitional unfolding of `halfSpaceShearCollocMatrix`. -/
lemma halfSpaceShearCollocMatrix_def {N : ℕ} (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    (D2 : Matrix (Fin N) (Fin N) ℂ) : halfSpaceShearCollocMatrix m omega kx D2 =
      ((m.rho * omega ^ 2 : ℝ) : ℂ) • 1 - kx ^ 2 • ((m.mu : ℂ) • 1) + (m.mu : ℂ) • D2 := by rfl
/-- Entrywise evaluation of `halfSpaceShearCollocMatrix`. -/
@[simp, grind =] lemma halfSpaceShearCollocMatrix_apply {N : ℕ} (m : ElasticMedium) (omega : ℝ)
    (kx : ℂ) (D2 : Matrix (Fin N) (Fin N) ℂ) (j i : Fin N) :
    halfSpaceShearCollocMatrix m omega kx D2 j i =
      ((m.rho * omega ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ) j i -
        kx ^ 2 * ((m.mu : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ) j i) + (m.mu : ℂ) * D2 j i := by
  rw [halfSpaceShearCollocMatrix_def]; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
/-- Row-wise bridge between `halfSpaceShearCollocMatrix` and `halfSpaceShearExpr`. -/
@[simp, grind =] theorem halfSpaceShearCollocMatrix_mulVec_apply {N : ℕ} (m : ElasticMedium)
    (omega : ℝ) (kx : ℂ) (D2 : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) (k : Fin N) :
    (halfSpaceShearCollocMatrix m omega kx D2 *ᵥ v) k =
      halfSpaceShearExpr m omega kx (v k) ((D2 *ᵥ v) k) := by
  rw [halfSpaceShearCollocMatrix_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    halfSpaceShearExpr_apply]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_pow]; ring

/-- Discretized `N × N` longitudinal Helmholtz matrix `ρ ω^2 I - k_x^2 (λ + 2μ) I + (λ + 2μ) D₂`. -/
noncomputable def halfSpaceLongCollocMatrix {N : ℕ} (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    (D2 : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((m.rho * omega ^ 2 : ℝ) : ℂ) • 1 - kx ^ 2 • ((m.lam + 2 * m.mu : ℂ) • 1) +
    (m.lam + 2 * m.mu : ℂ) • D2
/-- Definitional unfolding of `halfSpaceLongCollocMatrix`. -/
lemma halfSpaceLongCollocMatrix_def {N : ℕ} (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    (D2 : Matrix (Fin N) (Fin N) ℂ) : halfSpaceLongCollocMatrix m omega kx D2 =
      ((m.rho * omega ^ 2 : ℝ) : ℂ) • 1 - kx ^ 2 • ((m.lam + 2 * m.mu : ℂ) • 1) +
        (m.lam + 2 * m.mu : ℂ) • D2 := by rfl
/-- Entrywise evaluation of `halfSpaceLongCollocMatrix`. -/
@[simp, grind =] lemma halfSpaceLongCollocMatrix_apply {N : ℕ} (m : ElasticMedium) (omega : ℝ)
    (kx : ℂ) (D2 : Matrix (Fin N) (Fin N) ℂ) (j i : Fin N) :
    halfSpaceLongCollocMatrix m omega kx D2 j i =
      ((m.rho * omega ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ) j i -
        kx ^ 2 * ((m.lam + 2 * m.mu : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ) j i) +
        (m.lam + 2 * m.mu : ℂ) * D2 j i := by
  rw [halfSpaceLongCollocMatrix_def]; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
/-- Row-wise bridge between `halfSpaceLongCollocMatrix` and `halfSpaceLongitudinalExpr`. -/
@[simp, grind =] theorem halfSpaceLongCollocMatrix_mulVec_apply {N : ℕ} (m : ElasticMedium)
    (omega : ℝ) (kx : ℂ) (D2 : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) (k : Fin N) :
    (halfSpaceLongCollocMatrix m omega kx D2 *ᵥ v) k =
      halfSpaceLongitudinalExpr m omega kx (v k) ((D2 *ᵥ v) k) := by
  rw [halfSpaceLongCollocMatrix_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    halfSpaceLongitudinalExpr_apply]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_pow]; ring

private lemma halfSpaceShearExpr_zero_second_eq_zero {m : ElasticMedium} {omega : ℝ} {kx z : ℂ}
    (hkx : kx ^ 2 ≠ (m.sWaveNumber omega : ℂ) ^ 2)
    (hz : halfSpaceShearExpr m omega kx z 0 = 0) : z = 0 := by
  have hid : (m.mu : ℂ) * (m.sWaveNumber omega : ℂ) ^ 2 = (m.rho * omega ^ 2 : ℂ) := by
    have h0 : (m.mu : ℂ) * (m.sWaveNumber omega : ℂ) ^ 2 = ((m.rho * omega ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast m.mul_sWaveNumber_sq omega
    simpa [Complex.ofReal_mul, Complex.ofReal_pow] using h0
  have hfac : (m.mu : ℂ) * ((m.sWaveNumber omega : ℂ) ^ 2 - kx ^ 2) * z = 0 := by
    rw [halfSpaceShearExpr_apply, ← hid] at hz; linear_combination hz
  exact (mul_eq_zero.mp hfac).resolve_left
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr m.mu_pos.ne') (sub_ne_zero.mpr hkx.symm))

private lemma halfSpaceLongExpr_zero_second_eq_zero {m : ElasticMedium} {omega : ℝ} {kx z : ℂ}
    (hkx : kx ^ 2 ≠ (m.pWaveNumber omega : ℂ) ^ 2)
    (hz : halfSpaceLongitudinalExpr m omega kx z 0 = 0) : z = 0 := by
  have hid : (m.lam + 2 * m.mu : ℂ) * (m.pWaveNumber omega : ℂ) ^ 2 =
      (m.rho * omega ^ 2 : ℂ) := by
    have h0 : ((m.lam + 2 * m.mu : ℝ) : ℂ) * (m.pWaveNumber omega : ℂ) ^ 2 =
        ((m.rho * omega ^ 2 : ℝ) : ℂ) := by exact_mod_cast m.mul_pWaveNumber_sq omega
    simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
      using h0
  have hfac : (m.lam + 2 * m.mu : ℂ) * ((m.pWaveNumber omega : ℂ) ^ 2 - kx ^ 2) * z = 0 := by
    rw [halfSpaceLongitudinalExpr_apply, ← hid] at hz; linear_combination hz
  have hp : (m.lam + 2 * m.mu : ℂ) ≠ 0 := by
    have h0 : ((m.lam + 2 * m.mu : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr m.pWaveModulus_pos.ne'
    simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using h0
  exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp (sub_ne_zero.mpr hkx.symm))

private lemma mulVec_eq_zero_of_row_zero {N : ℕ} (D : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ)
    (k : Fin N) (hD : ∀ j : Fin N, D k j = 0) : (D *ᵥ v) k = 0 := by
  simp only [Matrix.mulVec, dotProduct, hD, zero_mul, Finset.sum_const_zero]

/-- Natural vanishing at the right-contour infinity node `⟨N - 1, _⟩` for non-bulk shear modes. -/
theorem halfSpaceShearCollocMatrix_right_last_eq_zero {N : ℕ} (hN : 2 ≤ N) (m : ElasticMedium)
    (omega : ℝ) {kx : ℂ} (ζ : ℂ) {v : Fin N → ℂ}
    (hv : (halfSpaceShearCollocMatrix m omega kx (rightExteriorDiff₂ N ζ) *ᵥ v)
      ⟨N - 1, by omega⟩ = 0) (hkx : kx ^ 2 ≠ (m.sWaveNumber omega : ℂ) ^ 2) :
    v ⟨N - 1, by omega⟩ = 0 := by
  rw [halfSpaceShearCollocMatrix_mulVec_apply,
    mulVec_eq_zero_of_row_zero _ _ _ (rightExteriorDiff₂_last_row hN ζ)] at hv
  exact halfSpaceShearExpr_zero_second_eq_zero hkx hv

/-- Natural vanishing at the right-contour infinity node `⟨N - 1, _⟩` for non-bulk P-modes. -/
theorem halfSpaceLongCollocMatrix_right_last_eq_zero {N : ℕ} (hN : 2 ≤ N) (m : ElasticMedium)
    (omega : ℝ) {kx : ℂ} (ζ : ℂ) {v : Fin N → ℂ}
    (hv : (halfSpaceLongCollocMatrix m omega kx (rightExteriorDiff₂ N ζ) *ᵥ v)
      ⟨N - 1, by omega⟩ = 0) (hkx : kx ^ 2 ≠ (m.pWaveNumber omega : ℂ) ^ 2) :
    v ⟨N - 1, by omega⟩ = 0 := by
  rw [halfSpaceLongCollocMatrix_mulVec_apply,
    mulVec_eq_zero_of_row_zero _ _ _ (rightExteriorDiff₂_last_row hN ζ)] at hv
  exact halfSpaceLongExpr_zero_second_eq_zero hkx hv

/-- Natural vanishing at the left-contour infinity node `⟨0, _⟩` for non-bulk shear modes. -/
theorem halfSpaceShearCollocMatrix_left_zero_eq_zero {N : ℕ} (hN : 2 ≤ N) (m : ElasticMedium)
    (omega : ℝ) {kx : ℂ} (ζ : ℂ) {v : Fin N → ℂ}
    (hv : (halfSpaceShearCollocMatrix m omega kx (leftExteriorDiff₂ N ζ) *ᵥ v) ⟨0, by omega⟩ = 0)
    (hkx : kx ^ 2 ≠ (m.sWaveNumber omega : ℂ) ^ 2) : v ⟨0, by omega⟩ = 0 := by
  rw [halfSpaceShearCollocMatrix_mulVec_apply,
    mulVec_eq_zero_of_row_zero _ _ _ (leftExteriorDiff₂_zero_row hN ζ)] at hv
  exact halfSpaceShearExpr_zero_second_eq_zero hkx hv

/-- Natural vanishing at the left-contour infinity node `⟨0, _⟩` for non-bulk longitudinal modes. -/
theorem halfSpaceLongCollocMatrix_left_zero_eq_zero {N : ℕ} (hN : 2 ≤ N) (m : ElasticMedium)
    (omega : ℝ) {kx : ℂ} (ζ : ℂ) {v : Fin N → ℂ}
    (hv : (halfSpaceLongCollocMatrix m omega kx (leftExteriorDiff₂ N ζ) *ᵥ v) ⟨0, by omega⟩ = 0)
    (hkx : kx ^ 2 ≠ (m.pWaveNumber omega : ℂ) ^ 2) : v ⟨0, by omega⟩ = 0 := by
  rw [halfSpaceLongCollocMatrix_mulVec_apply,
    mulVec_eq_zero_of_row_zero _ _ _ (leftExteriorDiff₂_zero_row hN ζ)] at hv
  exact halfSpaceLongExpr_zero_second_eq_zero hkx hv

/-! ### Merged `6N × 6N` Spectral Collocation State Space and Matrix Pencil -/

/-- Six field blocks of the merged collocation state vector `(φ₁, ψ₁, u_x, u_y, φ₂, ψ₂)`. -/
inductive CollocationSlot : Type
  | phi₁ | psi₁ | ux | uy | phi₂ | psi₂
  deriving DecidableEq, Repr

/-- Explicit finite enumeration of the six `CollocationSlot` components. -/
instance instFintypeCollocationSlot : Fintype CollocationSlot where
  elems := {.phi₁, .psi₁, .ux, .uy, .phi₂, .psi₂}
  complete s := by cases s <;> simp

/-- Exact cardinality `Fintype.card CollocationSlot = 6`. -/
@[simp, grind =] theorem card_collocationSlot : Fintype.card CollocationSlot = 6 := by decide
/-- Exact state-space dimension `Fintype.card (CollocationSlot × Fin N) = 6 * N`. -/
theorem card_collocationIdx (N : ℕ) :
    Fintype.card (CollocationSlot × Fin N) = 6 * N := by
  rw [Fintype.card_prod, card_collocationSlot, Fintype.card_fin]
/-- Exact companion dimension `Fintype.card ((CollocationSlot × Fin N) ⊕ ...) = 12 * N`. -/
theorem card_companionCollocationIdx (N : ℕ) :
    Fintype.card ((CollocationSlot × Fin N) ⊕ (CollocationSlot × Fin N)) = 12 * N := by
  rw [Fintype.card_sum, card_collocationIdx]; omega

/-- Extracts the `N`-node collocation slice associated with slot `s` from `u`. -/
def collocSlice {N : ℕ} (u : CollocationSlot × Fin N → ℂ) (s : CollocationSlot) : Fin N → ℂ :=
  fun k ↦ u (s, k)
/-- Definitional unfolding of `collocSlice`. -/
lemma collocSlice_def {N : ℕ} (u : CollocationSlot × Fin N → ℂ) (s : CollocationSlot) :
    collocSlice u s = fun k ↦ u (s, k) := by rfl
/-- Evaluation formula for `collocSlice`. -/
@[simp, grind =] lemma collocSlice_apply {N : ℕ} (u : CollocationSlot × Fin N → ℂ)
    (s : CollocationSlot) (k : Fin N) : collocSlice u s k = u (s, k) := by rfl

/-- Complex exterior rational-map scaling parameters `(ζ_{φ₁}, ζ_{ψ₁}, ζ_{φ₂}, ζ_{ψ₂})`. -/
@[ext]
structure ExteriorPathScalings where
  /-- Complex scaling parameter `ζ_{φ₁}` for the longitudinal potential in `halfSpace₁`. -/
  zetaPhi₁ : ℂ
  /-- Complex scaling parameter `ζ_{ψ₁}` for the shear potential in `halfSpace₁`. -/
  zetaPsi₁ : ℂ
  /-- Complex scaling parameter `ζ_{φ₂}` for the longitudinal potential in `halfSpace₂`. -/
  zetaPhi₂ : ℂ
  /-- Complex scaling parameter `ζ_{ψ₂}` for the shear potential in `halfSpace₂`. -/
  zetaPsi₂ : ℂ

/-- Non-degeneracy predicate asserting that all four complex contour scalings are nonzero. -/
def ExteriorPathScalings.Nonzero (cfg : ExteriorPathScalings) : Prop :=
  cfg.zetaPhi₁ ≠ 0 ∧ cfg.zetaPsi₁ ≠ 0 ∧ cfg.zetaPhi₂ ≠ 0 ∧ cfg.zetaPsi₂ ≠ 0
/-- Characterization of `ExteriorPathScalings.Nonzero`. -/
@[simp, grind =] lemma ExteriorPathScalings.nonzero_iff (cfg : ExteriorPathScalings) :
    cfg.Nonzero ↔ cfg.zetaPhi₁ ≠ 0 ∧ cfg.zetaPsi₁ ≠ 0 ∧ cfg.zetaPhi₂ ≠ 0 ∧ cfg.zetaPsi₂ ≠ 0 := by
  rfl

/-- Real exterior scaling vector `(10, 10, 10, 10)` for non-radiating evanescent sweeps. -/
def evanescentPathScalings : ExteriorPathScalings := ⟨10, 10, 10, 10⟩
/-- Mixed real-imaginary scalings `(10, 10 i, 10, 10 i)` for shear-leaky sweeps. -/
noncomputable def shearLeakyPathScalings : ExteriorPathScalings :=
  ⟨10, 10 * Complex.I, 10, 10 * Complex.I⟩
/-- Purely imaginary scalings `(10 i, 10 i, 10 i, 10 i)` for fully-leaky sweeps. -/
noncomputable def fullyLeakyPathScalings : ExteriorPathScalings :=
  ⟨10 * Complex.I, 10 * Complex.I, 10 * Complex.I, 10 * Complex.I⟩
/-- Non-degeneracy of `evanescentPathScalings`, `shearLeakyPathScalings`, and
`fullyLeakyPathScalings`. -/
theorem sweepPathScalings_nonzero : evanescentPathScalings.Nonzero ∧
    shearLeakyPathScalings.Nonzero ∧ fullyLeakyPathScalings.Nonzero := by
  have h10 : (10 : ℂ) ≠ 0 := by norm_num
  have h10I : (10 : ℂ) * Complex.I ≠ 0 := mul_ne_zero h10 Complex.I_ne_zero
  exact ⟨⟨h10, h10, h10, h10⟩, ⟨h10, h10I, h10, h10I⟩, ⟨h10I, h10I, h10I, h10I⟩⟩

/-- Elementary collocation row functional selecting node `i` of field slot `s`. -/
def collocPointRow {N : ℕ} (s : CollocationSlot) (i : Fin N) : CollocationSlot × Fin N → ℂ :=
  fun col ↦ if col.1 = s ∧ col.2 = i then 1 else 0
/-- Definitional unfolding of `collocPointRow`. -/
lemma collocPointRow_def {N : ℕ} (s : CollocationSlot) (i : Fin N) :
    collocPointRow s i = fun col ↦ if col.1 = s ∧ col.2 = i then 1 else 0 := by rfl
/-- Entrywise evaluation of `collocPointRow`. -/
@[simp, grind =] lemma collocPointRow_apply {N : ℕ} (s : CollocationSlot) (i : Fin N)
    (col : CollocationSlot × Fin N) :
    collocPointRow s i col = if col.1 = s ∧ col.2 = i then 1 else 0 := by rfl

/-- Elementary collocation row functional applying row `i` of `D` to field slot `s`. -/
def collocDiffRow {N : ℕ} (s : CollocationSlot) (D : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    CollocationSlot × Fin N → ℂ :=
  fun col ↦ if col.1 = s then D i col.2 else 0
/-- Definitional unfolding of `collocDiffRow`. -/
lemma collocDiffRow_def {N : ℕ} (s : CollocationSlot) (D : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    collocDiffRow s D i = fun col ↦ if col.1 = s then D i col.2 else 0 := by rfl
/-- Entrywise evaluation of `collocDiffRow`. -/
@[simp, grind =] lemma collocDiffRow_apply {N : ℕ} (s : CollocationSlot)
    (D : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) (col : CollocationSlot × Fin N) :
    collocDiffRow s D i col = if col.1 = s then D i col.2 else 0 := by rfl

private lemma dotProduct_collocPointRow {N : ℕ} (s : CollocationSlot) (i : Fin N)
    (u : CollocationSlot × Fin N → ℂ) : dotProduct (collocPointRow s i) u = collocSlice u s i := by
  have heq : ∀ c : CollocationSlot × Fin N, (c.1 = s ∧ c.2 = i) ↔ c = (s, i) := fun ⟨_, _⟩ ↦ by simp
  simp [dotProduct, collocPointRow_apply, heq, collocSlice_apply]

private lemma dotProduct_collocDiffRow {N : ℕ} (s : CollocationSlot)
    (D : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) (u : CollocationSlot × Fin N → ℂ) :
    dotProduct (collocDiffRow s D i) u = (D *ᵥ collocSlice u s) i := by
  simp only [dotProduct, collocDiffRow_apply, Fintype.sum_prod_type, Matrix.mulVec,
    collocSlice_apply]
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'; simp [hs']
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- Leading (`k_x^2`-coefficient) `6N × 6N` collocation matrix `L_2` of the merged pencil,
encoding interface rows at `y = ∓d` and `0` at the four Dirichlet infinity rows. -/
noncomputable def scmL₂ (w : SandwichedWaveguide) (_omega : ℝ) (_cfg : ExteriorPathScalings)
    (N : ℕ) : Matrix (CollocationSlot × Fin N) (CollocationSlot × Fin N) ℂ := fun ⟨s, k⟩ ↦
  let i₀ : Fin N := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.one_pos⟩
  let mc := w.core; let m₁ := w.halfSpace₁; let m₂ := w.halfSpace₂
  match s with
  | .phi₁ => if k.val = N - 1 then (m₁.lam : ℂ) • collocPointRow .phi₁ iLast
      else if k.val = 0 then 0
      else (-(m₁.lam + 2 * m₁.mu : ℂ)) • collocPointRow .phi₁ k
  | .psi₁ => if k.val = N - 1 then (m₁.mu : ℂ) • collocPointRow .psi₁ iLast
      else if k.val = 0 then 0
      else (-(m₁.mu : ℂ)) • collocPointRow .psi₁ k
  | .ux => if k.val = 0 ∨ k.val = N - 1 then 0
      else (-(mc.lam + 2 * mc.mu : ℂ)) • collocPointRow .ux k
  | .uy => if k.val = 0 ∨ k.val = N - 1 then 0 else (-(mc.mu : ℂ)) • collocPointRow .uy k
  | .phi₂ => if k.val = 0 then (m₂.lam : ℂ) • collocPointRow .phi₂ i₀
      else if k.val = N - 1 then 0
      else (-(m₂.lam + 2 * m₂.mu : ℂ)) • collocPointRow .phi₂ k
  | .psi₂ => if k.val = 0 then (m₂.mu : ℂ) • collocPointRow .psi₂ i₀
      else if k.val = N - 1 then 0
      else (-(m₂.mu : ℂ)) • collocPointRow .psi₂ k
/-- Definitional row unfolding of `scmL₂`. -/
lemma scmL₂_def (w : SandwichedWaveguide) (omega : ℝ) (cfg : ExteriorPathScalings) (N : ℕ)
    (s : CollocationSlot) (k : Fin N) : scmL₂ w omega cfg N (s, k) =
      let i₀ : Fin N := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
      let iLast : Fin N := ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.one_pos⟩
      let mc := w.core; let m₁ := w.halfSpace₁; let m₂ := w.halfSpace₂
      match s with
      | .phi₁ => if k.val = N - 1 then (m₁.lam : ℂ) • collocPointRow .phi₁ iLast
          else if k.val = 0 then 0
          else (-(m₁.lam + 2 * m₁.mu : ℂ)) • collocPointRow .phi₁ k
      | .psi₁ => if k.val = N - 1 then (m₁.mu : ℂ) • collocPointRow .psi₁ iLast
          else if k.val = 0 then 0
          else (-(m₁.mu : ℂ)) • collocPointRow .psi₁ k
      | .ux => if k.val = 0 ∨ k.val = N - 1 then 0
          else (-(mc.lam + 2 * mc.mu : ℂ)) • collocPointRow .ux k
      | .uy => if k.val = 0 ∨ k.val = N - 1 then 0 else (-(mc.mu : ℂ)) • collocPointRow .uy k
      | .phi₂ => if k.val = 0 then (m₂.lam : ℂ) • collocPointRow .phi₂ i₀
          else if k.val = N - 1 then 0
          else (-(m₂.lam + 2 * m₂.mu : ℂ)) • collocPointRow .phi₂ k
      | .psi₂ => if k.val = 0 then (m₂.mu : ℂ) • collocPointRow .psi₂ i₀
          else if k.val = N - 1 then 0
          else (-(m₂.mu : ℂ)) • collocPointRow .psi₂ k := by rfl

/-- Linear (`k_x`-coefficient) `6N × 6N` collocation matrix `L_1` of the merged pencil
(`0` on the four Dirichlet infinity rows and on interior half-space rows). -/
noncomputable def scmL₁ (w : SandwichedWaveguide) (_omega : ℝ) (cfg : ExteriorPathScalings)
    (N : ℕ) : Matrix (CollocationSlot × Fin N) (CollocationSlot × Fin N) ℂ := fun ⟨s, k⟩ ↦
  let i₀ : Fin N := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.one_pos⟩
  let mc := w.core; let m₁ := w.halfSpace₁; let m₂ := w.halfSpace₂
  let d1c := coreDiffMatrix₁ N w.halfThickness
  match s with
  | .phi₁ => if k.val = N - 1 then ((mc.lam : ℂ) * Complex.I) • collocPointRow .ux i₀ -
      (2 * (m₁.mu : ℂ) * Complex.I) • collocDiffRow .psi₁ (leftExteriorDiff₁ N cfg.zetaPsi₁) iLast
      else 0
  | .psi₁ => if k.val = N - 1 then ((mc.mu : ℂ) * Complex.I) • collocPointRow .uy i₀ -
      (2 * (m₁.mu : ℂ) * Complex.I) • collocDiffRow .phi₁ (leftExteriorDiff₁ N cfg.zetaPhi₁) iLast
      else 0
  | .ux => if k.val = 0 then (-Complex.I) • collocPointRow .phi₁ iLast
      else if k.val = N - 1 then (-Complex.I) • collocPointRow .phi₂ i₀
      else ((mc.lam + mc.mu : ℂ) * Complex.I) • collocDiffRow .uy d1c k
  | .uy => if k.val = 0 then (-Complex.I) • collocPointRow .psi₁ iLast
      else if k.val = N - 1 then (-Complex.I) • collocPointRow .psi₂ i₀
      else ((mc.lam + mc.mu : ℂ) * Complex.I) • collocDiffRow .ux d1c k
  | .phi₂ => if k.val = 0 then ((mc.lam : ℂ) * Complex.I) • collocPointRow .ux iLast -
      (2 * (m₂.mu : ℂ) * Complex.I) • collocDiffRow .psi₂ (rightExteriorDiff₁ N cfg.zetaPsi₂) i₀
      else 0
  | .psi₂ => if k.val = 0 then ((mc.mu : ℂ) * Complex.I) • collocPointRow .uy iLast -
      (2 * (m₂.mu : ℂ) * Complex.I) • collocDiffRow .phi₂ (rightExteriorDiff₁ N cfg.zetaPhi₂) i₀
      else 0
/-- Definitional row unfolding of `scmL₁`. -/
lemma scmL₁_def (w : SandwichedWaveguide) (omega : ℝ) (cfg : ExteriorPathScalings) (N : ℕ)
    (s : CollocationSlot) (k : Fin N) : scmL₁ w omega cfg N (s, k) =
      let i₀ : Fin N := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
      let iLast : Fin N := ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.one_pos⟩
      let mc := w.core; let m₁ := w.halfSpace₁; let m₂ := w.halfSpace₂
      let d1c := coreDiffMatrix₁ N w.halfThickness
      match s with
      | .phi₁ => if k.val = N - 1 then ((mc.lam : ℂ) * Complex.I) • collocPointRow .ux i₀ -
          (2 * (m₁.mu : ℂ) * Complex.I) •
            collocDiffRow .psi₁ (leftExteriorDiff₁ N cfg.zetaPsi₁) iLast else 0
      | .psi₁ => if k.val = N - 1 then ((mc.mu : ℂ) * Complex.I) • collocPointRow .uy i₀ -
          (2 * (m₁.mu : ℂ) * Complex.I) •
            collocDiffRow .phi₁ (leftExteriorDiff₁ N cfg.zetaPhi₁) iLast else 0
      | .ux => if k.val = 0 then (-Complex.I) • collocPointRow .phi₁ iLast
          else if k.val = N - 1 then (-Complex.I) • collocPointRow .phi₂ i₀
          else ((mc.lam + mc.mu : ℂ) * Complex.I) • collocDiffRow .uy d1c k
      | .uy => if k.val = 0 then (-Complex.I) • collocPointRow .psi₁ iLast
          else if k.val = N - 1 then (-Complex.I) • collocPointRow .psi₂ i₀
          else ((mc.lam + mc.mu : ℂ) * Complex.I) • collocDiffRow .ux d1c k
      | .phi₂ => if k.val = 0 then ((mc.lam : ℂ) * Complex.I) • collocPointRow .ux iLast -
          (2 * (m₂.mu : ℂ) * Complex.I) •
            collocDiffRow .psi₂ (rightExteriorDiff₁ N cfg.zetaPsi₂) i₀ else 0
      | .psi₂ => if k.val = 0 then ((mc.mu : ℂ) * Complex.I) • collocPointRow .uy iLast -
          (2 * (m₂.mu : ℂ) * Complex.I) •
            collocDiffRow .phi₂ (rightExteriorDiff₁ N cfg.zetaPhi₂) i₀ else 0 := by rfl

/-- Constant (`k_x^0`-coefficient) `6N × 6N` collocation matrix `L_0` of the merged pencil,
encoding interface rows at `y = ∓d` and Dirichlet zero boundary rows at infinity. -/
noncomputable def scmL₀ (w : SandwichedWaveguide) (omega : ℝ) (cfg : ExteriorPathScalings)
    (N : ℕ) : Matrix (CollocationSlot × Fin N) (CollocationSlot × Fin N) ℂ := fun ⟨s, k⟩ ↦
  let i₀ : Fin N := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.one_pos⟩
  let mc := w.core; let m₁ := w.halfSpace₁; let m₂ := w.halfSpace₂
  let d1c := coreDiffMatrix₁ N w.halfThickness; let d2c := coreDiffMatrix₂ N w.halfThickness
  match s with
  | .phi₁ => if k.val = N - 1 then (mc.lam + 2 * mc.mu : ℂ) • collocDiffRow .uy d1c i₀ -
      (m₁.lam + 2 * m₁.mu : ℂ) • collocDiffRow .phi₁ (leftExteriorDiff₂ N cfg.zetaPhi₁) iLast
      else if k.val = 0 then collocPointRow .phi₁ i₀
      else (m₁.rho * omega ^ 2 : ℂ) • collocPointRow .phi₁ k +
        (m₁.lam + 2 * m₁.mu : ℂ) • collocDiffRow .phi₁ (leftExteriorDiff₂ N cfg.zetaPhi₁) k
  | .psi₁ => if k.val = N - 1 then (mc.mu : ℂ) • collocDiffRow .ux d1c i₀ +
      (m₁.mu : ℂ) • collocDiffRow .psi₁ (leftExteriorDiff₂ N cfg.zetaPsi₁) iLast
      else if k.val = 0 then collocPointRow .psi₁ i₀
      else (m₁.rho * omega ^ 2 : ℂ) • collocPointRow .psi₁ k +
        (m₁.mu : ℂ) • collocDiffRow .psi₁ (leftExteriorDiff₂ N cfg.zetaPsi₁) k
  | .ux => if k.val = 0 then
        collocPointRow .ux i₀ + collocDiffRow .psi₁ (leftExteriorDiff₁ N cfg.zetaPsi₁) iLast
      else if k.val = N - 1 then
        collocPointRow .ux iLast + collocDiffRow .psi₂ (rightExteriorDiff₁ N cfg.zetaPsi₂) i₀
      else (mc.rho * omega ^ 2 : ℂ) • collocPointRow .ux k + (mc.mu : ℂ) • collocDiffRow .ux d2c k
  | .uy => if k.val = 0 then
        collocPointRow .uy i₀ - collocDiffRow .phi₁ (leftExteriorDiff₁ N cfg.zetaPhi₁) iLast
      else if k.val = N - 1 then
        collocPointRow .uy iLast - collocDiffRow .phi₂ (rightExteriorDiff₁ N cfg.zetaPhi₂) i₀
      else (mc.rho * omega ^ 2 : ℂ) • collocPointRow .uy k +
        (mc.lam + 2 * mc.mu : ℂ) • collocDiffRow .uy d2c k
  | .phi₂ => if k.val = 0 then (mc.lam + 2 * mc.mu : ℂ) • collocDiffRow .uy d1c iLast -
      (m₂.lam + 2 * m₂.mu : ℂ) • collocDiffRow .phi₂ (rightExteriorDiff₂ N cfg.zetaPhi₂) i₀
      else if k.val = N - 1 then collocPointRow .phi₂ iLast
      else (m₂.rho * omega ^ 2 : ℂ) • collocPointRow .phi₂ k +
        (m₂.lam + 2 * m₂.mu : ℂ) • collocDiffRow .phi₂ (rightExteriorDiff₂ N cfg.zetaPhi₂) k
  | .psi₂ => if k.val = 0 then (mc.mu : ℂ) • collocDiffRow .ux d1c iLast +
      (m₂.mu : ℂ) • collocDiffRow .psi₂ (rightExteriorDiff₂ N cfg.zetaPsi₂) i₀
      else if k.val = N - 1 then collocPointRow .psi₂ iLast
      else (m₂.rho * omega ^ 2 : ℂ) • collocPointRow .psi₂ k +
        (m₂.mu : ℂ) • collocDiffRow .psi₂ (rightExteriorDiff₂ N cfg.zetaPsi₂) k
/-- Definitional row unfolding of `scmL₀`. -/
lemma scmL₀_def (w : SandwichedWaveguide) (omega : ℝ) (cfg : ExteriorPathScalings) (N : ℕ)
    (s : CollocationSlot) (k : Fin N) : scmL₀ w omega cfg N (s, k) =
      let i₀ : Fin N := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
      let iLast : Fin N := ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.one_pos⟩
      let mc := w.core; let m₁ := w.halfSpace₁; let m₂ := w.halfSpace₂
      let d1c := coreDiffMatrix₁ N w.halfThickness; let d2c := coreDiffMatrix₂ N w.halfThickness
      match s with
      | .phi₁ => if k.val = N - 1 then (mc.lam + 2 * mc.mu : ℂ) • collocDiffRow .uy d1c i₀ -
          (m₁.lam + 2 * m₁.mu : ℂ) • collocDiffRow .phi₁ (leftExteriorDiff₂ N cfg.zetaPhi₁) iLast
          else if k.val = 0 then collocPointRow .phi₁ i₀
          else (m₁.rho * omega ^ 2 : ℂ) • collocPointRow .phi₁ k +
            (m₁.lam + 2 * m₁.mu : ℂ) • collocDiffRow .phi₁ (leftExteriorDiff₂ N cfg.zetaPhi₁) k
      | .psi₁ => if k.val = N - 1 then (mc.mu : ℂ) • collocDiffRow .ux d1c i₀ +
          (m₁.mu : ℂ) • collocDiffRow .psi₁ (leftExteriorDiff₂ N cfg.zetaPsi₁) iLast
          else if k.val = 0 then collocPointRow .psi₁ i₀
          else (m₁.rho * omega ^ 2 : ℂ) • collocPointRow .psi₁ k +
            (m₁.mu : ℂ) • collocDiffRow .psi₁ (leftExteriorDiff₂ N cfg.zetaPsi₁) k
      | .ux => if k.val = 0 then
            collocPointRow .ux i₀ + collocDiffRow .psi₁ (leftExteriorDiff₁ N cfg.zetaPsi₁) iLast
          else if k.val = N - 1 then
            collocPointRow .ux iLast + collocDiffRow .psi₂ (rightExteriorDiff₁ N cfg.zetaPsi₂) i₀
          else (mc.rho * omega ^ 2 : ℂ) • collocPointRow .ux k +
            (mc.mu : ℂ) • collocDiffRow .ux d2c k
      | .uy => if k.val = 0 then
            collocPointRow .uy i₀ - collocDiffRow .phi₁ (leftExteriorDiff₁ N cfg.zetaPhi₁) iLast
          else if k.val = N - 1 then
            collocPointRow .uy iLast - collocDiffRow .phi₂ (rightExteriorDiff₁ N cfg.zetaPhi₂) i₀
          else (mc.rho * omega ^ 2 : ℂ) • collocPointRow .uy k +
            (mc.lam + 2 * mc.mu : ℂ) • collocDiffRow .uy d2c k
      | .phi₂ => if k.val = 0 then (mc.lam + 2 * mc.mu : ℂ) • collocDiffRow .uy d1c iLast -
          (m₂.lam + 2 * m₂.mu : ℂ) • collocDiffRow .phi₂ (rightExteriorDiff₂ N cfg.zetaPhi₂) i₀
          else if k.val = N - 1 then collocPointRow .phi₂ iLast
          else (m₂.rho * omega ^ 2 : ℂ) • collocPointRow .phi₂ k +
            (m₂.lam + 2 * m₂.mu : ℂ) • collocDiffRow .phi₂ (rightExteriorDiff₂ N cfg.zetaPhi₂) k
      | .psi₂ => if k.val = 0 then (mc.mu : ℂ) • collocDiffRow .ux d1c iLast +
          (m₂.mu : ℂ) • collocDiffRow .psi₂ (rightExteriorDiff₂ N cfg.zetaPsi₂) i₀
          else if k.val = N - 1 then collocPointRow .psi₂ iLast
          else (m₂.rho * omega ^ 2 : ℂ) • collocPointRow .psi₂ k +
            (m₂.mu : ℂ) • collocDiffRow .psi₂ (rightExteriorDiff₂ N cfg.zetaPsi₂) k := by rfl

/-! ### Row-by-Row Pencil Characterization, Dirichlet Infinity BCs, and Non-Bulk Equivalence -/

/-- Discretized governing equations on all strictly interior (`0 < k < N - 1`) collocation rows
across all six slots. -/
def IsScmGoverningCollocation (w : SandwichedWaveguide) (omega : ℝ) (cfg : ExteriorPathScalings)
    (N : ℕ) (kx : ℂ) (u : CollocationSlot × Fin N → ℂ) : Prop :=
  (∀ k : Fin N, 0 < k.val → k.val < N - 1 → halfSpaceLongitudinalExpr w.halfSpace₁ omega kx
      (collocSlice u .phi₁ k) ((leftExteriorDiff₂ N cfg.zetaPhi₁ *ᵥ collocSlice u .phi₁) k) = 0) ∧
    (∀ k : Fin N, 0 < k.val → k.val < N - 1 → halfSpaceShearExpr w.halfSpace₁ omega kx
      (collocSlice u .psi₁ k) ((leftExteriorDiff₂ N cfg.zetaPsi₁ *ᵥ collocSlice u .psi₁) k) = 0) ∧
    (∀ k : Fin N, 0 < k.val → k.val < N - 1 → waveguideMotionXExpr w.core omega kx
      (collocSlice u .ux k) ((coreDiffMatrix₁ N w.halfThickness *ᵥ collocSlice u .uy) k)
      ((coreDiffMatrix₂ N w.halfThickness *ᵥ collocSlice u .ux) k) = 0) ∧
    (∀ k : Fin N, 0 < k.val → k.val < N - 1 → waveguideMotionYExpr w.core omega kx
      (collocSlice u .uy k) ((coreDiffMatrix₁ N w.halfThickness *ᵥ collocSlice u .ux) k)
      ((coreDiffMatrix₂ N w.halfThickness *ᵥ collocSlice u .uy) k) = 0) ∧
    (∀ k : Fin N, 0 < k.val → k.val < N - 1 → halfSpaceLongitudinalExpr w.halfSpace₂ omega kx
      (collocSlice u .phi₂ k) ((rightExteriorDiff₂ N cfg.zetaPhi₂ *ᵥ collocSlice u .phi₂) k) = 0) ∧
    (∀ k : Fin N, 0 < k.val → k.val < N - 1 → halfSpaceShearExpr w.halfSpace₂ omega kx
      (collocSlice u .psi₂ k) ((rightExteriorDiff₂ N cfg.zetaPsi₂ *ᵥ collocSlice u .psi₂) k) = 0)
/-- Characterization of `IsScmGoverningCollocation`. -/
@[simp, grind =] lemma isScmGoverningCollocation_iff (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) (N : ℕ) (kx : ℂ) (u : CollocationSlot × Fin N → ℂ) :
    IsScmGoverningCollocation w omega cfg N kx u ↔
      (∀ k : Fin N, 0 < k.val → k.val < N - 1 → halfSpaceLongitudinalExpr w.halfSpace₁ omega kx
          (collocSlice u .phi₁ k)
          ((leftExteriorDiff₂ N cfg.zetaPhi₁ *ᵥ collocSlice u .phi₁) k) = 0) ∧
        (∀ k : Fin N, 0 < k.val → k.val < N - 1 → halfSpaceShearExpr w.halfSpace₁ omega kx
          (collocSlice u .psi₁ k)
          ((leftExteriorDiff₂ N cfg.zetaPsi₁ *ᵥ collocSlice u .psi₁) k) = 0) ∧
        (∀ k : Fin N, 0 < k.val → k.val < N - 1 → waveguideMotionXExpr w.core omega kx
          (collocSlice u .ux k) ((coreDiffMatrix₁ N w.halfThickness *ᵥ collocSlice u .uy) k)
          ((coreDiffMatrix₂ N w.halfThickness *ᵥ collocSlice u .ux) k) = 0) ∧
        (∀ k : Fin N, 0 < k.val → k.val < N - 1 → waveguideMotionYExpr w.core omega kx
          (collocSlice u .uy k) ((coreDiffMatrix₁ N w.halfThickness *ᵥ collocSlice u .ux) k)
          ((coreDiffMatrix₂ N w.halfThickness *ᵥ collocSlice u .uy) k) = 0) ∧
        (∀ k : Fin N, 0 < k.val → k.val < N - 1 → halfSpaceLongitudinalExpr w.halfSpace₂ omega kx
          (collocSlice u .phi₂ k)
          ((rightExteriorDiff₂ N cfg.zetaPhi₂ *ᵥ collocSlice u .phi₂) k) = 0) ∧
        (∀ k : Fin N, 0 < k.val → k.val < N - 1 → halfSpaceShearExpr w.halfSpace₂ omega kx
          (collocSlice u .psi₂ k)
          ((rightExteriorDiff₂ N cfg.zetaPsi₂ *ᵥ collocSlice u .psi₂) k) = 0) := by rfl

/-- Discretized traction and displacement continuity coupling core node `iCore` to exterior node
`iExt` of half-space `mh` with potential slots `sPhi, sPsi`. -/
def IsScmInterfaceAt {N : ℕ} (mc mh : ElasticMedium)
    (d1c d1Phi d2Phi d1Psi d2Psi : Matrix (Fin N) (Fin N) ℂ) (iCore iExt : Fin N) (kx : ℂ)
    (u : CollocationSlot × Fin N → ℂ) (sPhi sPsi : CollocationSlot) : Prop :=
  normalStressJumpExpr mc mh kx (collocSlice u .ux iCore) ((d1c *ᵥ collocSlice u .uy) iCore)
      (collocSlice u sPhi iExt) ((d2Phi *ᵥ collocSlice u sPhi) iExt)
      ((d1Psi *ᵥ collocSlice u sPsi) iExt) = 0 ∧
    shearStressJumpExpr mc mh kx (collocSlice u .uy iCore) ((d1c *ᵥ collocSlice u .ux) iCore)
      ((d1Phi *ᵥ collocSlice u sPhi) iExt) (collocSlice u sPsi iExt)
      ((d2Psi *ᵥ collocSlice u sPsi) iExt) = 0 ∧
    tangentialDispJumpExpr kx (collocSlice u .ux iCore) (collocSlice u sPhi iExt)
      ((d1Psi *ᵥ collocSlice u sPsi) iExt) = 0 ∧
    normalDispJumpExpr kx (collocSlice u .uy iCore) ((d1Phi *ᵥ collocSlice u sPhi) iExt)
      (collocSlice u sPsi iExt) = 0
/-- Characterization of `IsScmInterfaceAt`. -/
@[simp, grind =] lemma isScmInterfaceAt_iff {N : ℕ} (mc mh : ElasticMedium)
    (d1c d1Phi d2Phi d1Psi d2Psi : Matrix (Fin N) (Fin N) ℂ) (iCore iExt : Fin N) (kx : ℂ)
    (u : CollocationSlot × Fin N → ℂ) (sPhi sPsi : CollocationSlot) :
    IsScmInterfaceAt mc mh d1c d1Phi d2Phi d1Psi d2Psi iCore iExt kx u sPhi sPsi ↔
      normalStressJumpExpr mc mh kx (collocSlice u .ux iCore) ((d1c *ᵥ collocSlice u .uy) iCore)
          (collocSlice u sPhi iExt) ((d2Phi *ᵥ collocSlice u sPhi) iExt)
          ((d1Psi *ᵥ collocSlice u sPsi) iExt) = 0 ∧
        shearStressJumpExpr mc mh kx (collocSlice u .uy iCore) ((d1c *ᵥ collocSlice u .ux) iCore)
          ((d1Phi *ᵥ collocSlice u sPhi) iExt) (collocSlice u sPsi iExt)
          ((d2Psi *ᵥ collocSlice u sPsi) iExt) = 0 ∧
        tangentialDispJumpExpr kx (collocSlice u .ux iCore) (collocSlice u sPhi iExt)
          ((d1Psi *ᵥ collocSlice u sPsi) iExt) = 0 ∧
        normalDispJumpExpr kx (collocSlice u .uy iCore) ((d1Phi *ᵥ collocSlice u sPhi) iExt)
          (collocSlice u sPsi iExt) = 0 := by rfl

/-- Dirichlet zero boundary conditions at the four Chebyshev infinity endpoints:
`φ₁(0) = 0`, `Ψ₁(0) = 0`, `φ₂(N - 1) = 0`, and `Ψ₂(N - 1) = 0`. -/
def IsScmInfinityDirichlet {N : ℕ} (hN : 0 < N) (u : CollocationSlot × Fin N → ℂ) : Prop :=
  u (.phi₁, ⟨0, hN⟩) = 0 ∧ u (.psi₁, ⟨0, hN⟩) = 0 ∧
    u (.phi₂, ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) = 0 ∧
    u (.psi₂, ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) = 0
/-- Definitional unfolding of `IsScmInfinityDirichlet`. -/
lemma isScmInfinityDirichlet_def {N : ℕ} (hN : 0 < N) (u : CollocationSlot × Fin N → ℂ) :
    IsScmInfinityDirichlet hN u ↔
      u (.phi₁, ⟨0, hN⟩) = 0 ∧ u (.psi₁, ⟨0, hN⟩) = 0 ∧
        u (.phi₂, ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) = 0 ∧
        u (.psi₂, ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) = 0 := by rfl
/-- Characterization of `IsScmInfinityDirichlet`. -/
@[simp, grind =] lemma isScmInfinityDirichlet_iff {N : ℕ} (hN : 0 < N)
    (u : CollocationSlot × Fin N → ℂ) : IsScmInfinityDirichlet hN u ↔
    u (.phi₁, ⟨0, hN⟩) = 0 ∧ u (.psi₁, ⟨0, hN⟩) = 0 ∧
      u (.phi₂, ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) = 0 ∧
      u (.psi₂, ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) = 0 := by rfl

/-- Unreplaced discretized half-space Helmholtz equations evaluated at the four Chebyshev
infinity endpoints (`k = 0` for `φ₁, Ψ₁` and `k = N - 1` for `φ₂, Ψ₂`). -/
def IsScmHelmholtzAtInfinity (w : SandwichedWaveguide) (omega : ℝ) (cfg : ExteriorPathScalings)
    {N : ℕ} (hN : 0 < N) (kx : ℂ) (u : CollocationSlot × Fin N → ℂ) : Prop :=
  (halfSpaceLongCollocMatrix w.halfSpace₁ omega kx (leftExteriorDiff₂ N cfg.zetaPhi₁) *ᵥ
      collocSlice u .phi₁) ⟨0, hN⟩ = 0 ∧
    (halfSpaceShearCollocMatrix w.halfSpace₁ omega kx (leftExteriorDiff₂ N cfg.zetaPsi₁) *ᵥ
      collocSlice u .psi₁) ⟨0, hN⟩ = 0 ∧
    (halfSpaceLongCollocMatrix w.halfSpace₂ omega kx (rightExteriorDiff₂ N cfg.zetaPhi₂) *ᵥ
      collocSlice u .phi₂) ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 ∧
    (halfSpaceShearCollocMatrix w.halfSpace₂ omega kx (rightExteriorDiff₂ N cfg.zetaPsi₂) *ᵥ
      collocSlice u .psi₂) ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0
/-- Definitional unfolding of `IsScmHelmholtzAtInfinity`. -/
lemma isScmHelmholtzAtInfinity_def (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) {N : ℕ} (hN : 0 < N) (kx : ℂ)
    (u : CollocationSlot × Fin N → ℂ) : IsScmHelmholtzAtInfinity w omega cfg hN kx u ↔
    (halfSpaceLongCollocMatrix w.halfSpace₁ omega kx (leftExteriorDiff₂ N cfg.zetaPhi₁) *ᵥ
        collocSlice u .phi₁) ⟨0, hN⟩ = 0 ∧
      (halfSpaceShearCollocMatrix w.halfSpace₁ omega kx (leftExteriorDiff₂ N cfg.zetaPsi₁) *ᵥ
        collocSlice u .psi₁) ⟨0, hN⟩ = 0 ∧
      (halfSpaceLongCollocMatrix w.halfSpace₂ omega kx (rightExteriorDiff₂ N cfg.zetaPhi₂) *ᵥ
        collocSlice u .phi₂) ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 ∧
      (halfSpaceShearCollocMatrix w.halfSpace₂ omega kx (rightExteriorDiff₂ N cfg.zetaPsi₂) *ᵥ
        collocSlice u .psi₂) ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 := by rfl
/-- Characterization of `IsScmHelmholtzAtInfinity`. -/
@[simp, grind =] lemma isScmHelmholtzAtInfinity_iff (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) {N : ℕ} (hN : 0 < N) (kx : ℂ)
    (u : CollocationSlot × Fin N → ℂ) : IsScmHelmholtzAtInfinity w omega cfg hN kx u ↔
    (halfSpaceLongCollocMatrix w.halfSpace₁ omega kx (leftExteriorDiff₂ N cfg.zetaPhi₁) *ᵥ
        collocSlice u .phi₁) ⟨0, hN⟩ = 0 ∧
      (halfSpaceShearCollocMatrix w.halfSpace₁ omega kx (leftExteriorDiff₂ N cfg.zetaPsi₁) *ᵥ
        collocSlice u .psi₁) ⟨0, hN⟩ = 0 ∧
      (halfSpaceLongCollocMatrix w.halfSpace₂ omega kx (rightExteriorDiff₂ N cfg.zetaPhi₂) *ᵥ
        collocSlice u .phi₂) ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 ∧
      (halfSpaceShearCollocMatrix w.halfSpace₂ omega kx (rightExteriorDiff₂ N cfg.zetaPsi₂) *ᵥ
        collocSlice u .psi₂) ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 := by rfl

/-- Any vector satisfying the Dirichlet zero boundary conditions at infinity (`2 ≤ N`) satisfies
the unreplaced discretized Helmholtz equations at all four infinity rows. -/
theorem IsScmInfinityDirichlet.isScmHelmholtzAtInfinity (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) {N : ℕ} (hN : 2 ≤ N) (kx : ℂ)
    {u : CollocationSlot × Fin N → ℂ} (hDir : IsScmInfinityDirichlet (by omega : 0 < N) u) :
    IsScmHelmholtzAtInfinity w omega cfg (by omega : 0 < N) kx u := by
  obtain ⟨hPhi₁, hPsi₁, hPhi₂, hPsi₂⟩ := (isScmInfinityDirichlet_iff (by omega : 0 < N) u).mp hDir
  rw [isScmHelmholtzAtInfinity_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [halfSpaceLongCollocMatrix_mulVec_apply, collocSlice_apply, hPhi₁,
      mulVec_eq_zero_of_row_zero _ _ _ (leftExteriorDiff₂_zero_row hN cfg.zetaPhi₁),
      halfSpaceLongitudinalExpr_apply]; ring
  · rw [halfSpaceShearCollocMatrix_mulVec_apply, collocSlice_apply, hPsi₁,
      mulVec_eq_zero_of_row_zero _ _ _ (leftExteriorDiff₂_zero_row hN cfg.zetaPsi₁),
      halfSpaceShearExpr_apply]; ring
  · rw [halfSpaceLongCollocMatrix_mulVec_apply, collocSlice_apply, hPhi₂,
      mulVec_eq_zero_of_row_zero _ _ _ (rightExteriorDiff₂_last_row hN cfg.zetaPhi₂),
      halfSpaceLongitudinalExpr_apply]; ring
  · rw [halfSpaceShearCollocMatrix_mulVec_apply, collocSlice_apply, hPsi₂,
      mulVec_eq_zero_of_row_zero _ _ _ (rightExteriorDiff₂_last_row hN cfg.zetaPsi₂),
      halfSpaceShearExpr_apply]; ring

/-- For non-bulk axial wavenumbers `kx` (`kx^2 ≠ k_{l_j}^2, k_{t_j}^2`) and `2 ≤ N`, the
Dirichlet zero boundary conditions at infinity are equivalent to the unreplaced discretized
Helmholtz rows at infinity. -/
theorem isScmInfinityDirichlet_iff_isScmHelmholtzAtInfinity (w : SandwichedWaveguide)
    (omega : ℝ) (cfg : ExteriorPathScalings) {N : ℕ} (hN : 2 ≤ N) {kx : ℂ}
    (hkx_p₁ : kx ^ 2 ≠ (w.halfSpace₁.pWaveNumber omega : ℂ) ^ 2)
    (hkx_s₁ : kx ^ 2 ≠ (w.halfSpace₁.sWaveNumber omega : ℂ) ^ 2)
    (hkx_p₂ : kx ^ 2 ≠ (w.halfSpace₂.pWaveNumber omega : ℂ) ^ 2)
    (hkx_s₂ : kx ^ 2 ≠ (w.halfSpace₂.sWaveNumber omega : ℂ) ^ 2)
    (u : CollocationSlot × Fin N → ℂ) :
    IsScmInfinityDirichlet (by omega : 0 < N) u ↔
      IsScmHelmholtzAtInfinity w omega cfg (by omega : 0 < N) kx u := by
  refine ⟨fun h ↦ h.isScmHelmholtzAtInfinity w omega cfg hN kx, fun h ↦ ?_⟩
  obtain ⟨hPhi₁, hPsi₁, hPhi₂, hPsi₂⟩ := (isScmHelmholtzAtInfinity_iff _ _ _ _ _ _).mp h
  rw [isScmInfinityDirichlet_iff]
  exact ⟨halfSpaceLongCollocMatrix_left_zero_eq_zero hN w.halfSpace₁ omega cfg.zetaPhi₁
      hPhi₁ hkx_p₁,
    halfSpaceShearCollocMatrix_left_zero_eq_zero hN w.halfSpace₁ omega cfg.zetaPsi₁
      hPsi₁ hkx_s₁,
    halfSpaceLongCollocMatrix_right_last_eq_zero hN w.halfSpace₂ omega cfg.zetaPhi₂
      hPhi₂ hkx_p₂,
    halfSpaceShearCollocMatrix_right_last_eq_zero hN w.halfSpace₂ omega cfg.zetaPsi₂
      hPsi₂ hkx_s₂⟩

private lemma scmQuadPencil_row (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) {N : ℕ} (kx : ℂ) (u : CollocationSlot × Fin N → ℂ)
    (s : CollocationSlot) (k : Fin N) :
    (Matrix.quadPencilEval (scmL₂ w omega cfg N) (scmL₁ w omega cfg N) (scmL₀ w omega cfg N)
        kx *ᵥ u) (s, k) =
      let i₀ : Fin N := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
      let iLast : Fin N := ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.one_pos⟩
      let d1c := coreDiffMatrix₁ N w.halfThickness; let d2c := coreDiffMatrix₂ N w.halfThickness
      match s with
      | .phi₁ => if k.val = N - 1 then normalStressJumpExpr w.core w.halfSpace₁ kx
          (collocSlice u .ux i₀) ((d1c *ᵥ collocSlice u .uy) i₀) (collocSlice u .phi₁ iLast)
          ((leftExteriorDiff₂ N cfg.zetaPhi₁ *ᵥ collocSlice u .phi₁) iLast)
          ((leftExteriorDiff₁ N cfg.zetaPsi₁ *ᵥ collocSlice u .psi₁) iLast)
          else if k.val = 0 then collocSlice u .phi₁ i₀
          else halfSpaceLongitudinalExpr w.halfSpace₁ omega kx (collocSlice u .phi₁ k)
            ((leftExteriorDiff₂ N cfg.zetaPhi₁ *ᵥ collocSlice u .phi₁) k)
      | .psi₁ => if k.val = N - 1 then shearStressJumpExpr w.core w.halfSpace₁ kx
          (collocSlice u .uy i₀) ((d1c *ᵥ collocSlice u .ux) i₀)
          ((leftExteriorDiff₁ N cfg.zetaPhi₁ *ᵥ collocSlice u .phi₁) iLast)
          (collocSlice u .psi₁ iLast)
          ((leftExteriorDiff₂ N cfg.zetaPsi₁ *ᵥ collocSlice u .psi₁) iLast)
          else if k.val = 0 then collocSlice u .psi₁ i₀
          else halfSpaceShearExpr w.halfSpace₁ omega kx (collocSlice u .psi₁ k)
            ((leftExteriorDiff₂ N cfg.zetaPsi₁ *ᵥ collocSlice u .psi₁) k)
      | .ux => if k.val = 0 then tangentialDispJumpExpr kx (collocSlice u .ux i₀)
          (collocSlice u .phi₁ iLast)
          ((leftExteriorDiff₁ N cfg.zetaPsi₁ *ᵥ collocSlice u .psi₁) iLast)
          else if k.val = N - 1 then tangentialDispJumpExpr kx (collocSlice u .ux iLast)
            (collocSlice u .phi₂ i₀) ((rightExteriorDiff₁ N cfg.zetaPsi₂ *ᵥ collocSlice u .psi₂) i₀)
          else waveguideMotionXExpr w.core omega kx (collocSlice u .ux k)
            ((d1c *ᵥ collocSlice u .uy) k) ((d2c *ᵥ collocSlice u .ux) k)
      | .uy => if k.val = 0 then normalDispJumpExpr kx (collocSlice u .uy i₀)
          ((leftExteriorDiff₁ N cfg.zetaPhi₁ *ᵥ collocSlice u .phi₁) iLast)
          (collocSlice u .psi₁ iLast)
          else if k.val = N - 1 then normalDispJumpExpr kx (collocSlice u .uy iLast)
            ((rightExteriorDiff₁ N cfg.zetaPhi₂ *ᵥ collocSlice u .phi₂) i₀)
            (collocSlice u .psi₂ i₀)
          else waveguideMotionYExpr w.core omega kx (collocSlice u .uy k)
            ((d1c *ᵥ collocSlice u .ux) k) ((d2c *ᵥ collocSlice u .uy) k)
      | .phi₂ => if k.val = 0 then normalStressJumpExpr w.core w.halfSpace₂ kx
          (collocSlice u .ux iLast) ((d1c *ᵥ collocSlice u .uy) iLast) (collocSlice u .phi₂ i₀)
          ((rightExteriorDiff₂ N cfg.zetaPhi₂ *ᵥ collocSlice u .phi₂) i₀)
          ((rightExteriorDiff₁ N cfg.zetaPsi₂ *ᵥ collocSlice u .psi₂) i₀)
          else if k.val = N - 1 then collocSlice u .phi₂ iLast
          else halfSpaceLongitudinalExpr w.halfSpace₂ omega kx (collocSlice u .phi₂ k)
            ((rightExteriorDiff₂ N cfg.zetaPhi₂ *ᵥ collocSlice u .phi₂) k)
      | .psi₂ => if k.val = 0 then shearStressJumpExpr w.core w.halfSpace₂ kx
          (collocSlice u .uy iLast) ((d1c *ᵥ collocSlice u .ux) iLast)
          ((rightExteriorDiff₁ N cfg.zetaPhi₂ *ᵥ collocSlice u .phi₂) i₀)
          (collocSlice u .psi₂ i₀)
          ((rightExteriorDiff₂ N cfg.zetaPsi₂ *ᵥ collocSlice u .psi₂) i₀)
          else if k.val = N - 1 then collocSlice u .psi₂ iLast
          else halfSpaceShearExpr w.halfSpace₂ omega kx (collocSlice u .psi₂ k)
            ((rightExteriorDiff₂ N cfg.zetaPsi₂ *ᵥ collocSlice u .psi₂) k) := by
  have hmv : ∀ M : Matrix (CollocationSlot × Fin N) (CollocationSlot × Fin N) ℂ,
      (M *ᵥ u) (s, k) = M (s, k) ⬝ᵥ u := fun _ ↦ rfl
  rw [Matrix.quadPencilEval_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, hmv, smul_eq_mul, scmL₂_def, scmL₁_def, scmL₀_def]
  cases s <;> dsimp only <;> split_ifs <;> (try omega) <;>
    simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, zero_dotProduct,
      dotProduct_collocPointRow, dotProduct_collocDiffRow, smul_eq_mul,
      normalStressJumpExpr_apply, shearStressJumpExpr_apply, tangentialDispJumpExpr_apply,
      normalDispJumpExpr_apply, waveguideMotionXExpr_apply, waveguideMotionYExpr_apply,
      halfSpaceLongitudinalExpr_apply, halfSpaceShearExpr_apply] <;> ring

/-- Exact row-by-row characterization of the `6N × 6N` collocation pencil (`3 ≤ N`): `u` lies in
the kernel iff all strictly interior rows satisfy `IsScmGoverningCollocation`, all eight lower and
upper interface continuity rows (`IsScmInterfaceAt` at `y = -d` and `y = +d`) hold, and the four
Dirichlet zero boundary rows at infinity (`IsScmInfinityDirichlet`) hold. -/
theorem scmQuadPencil_mulVec_eq_zero_iff (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) {N : ℕ} (hN : 3 ≤ N) (kx : ℂ)
    (u : CollocationSlot × Fin N → ℂ) :
    Matrix.quadPencilEval (scmL₂ w omega cfg N) (scmL₁ w omega cfg N) (scmL₀ w omega cfg N)
        kx *ᵥ u = 0 ↔
      IsScmGoverningCollocation w omega cfg N kx u ∧
        IsScmInterfaceAt w.core w.halfSpace₁ (coreDiffMatrix₁ N w.halfThickness)
          (leftExteriorDiff₁ N cfg.zetaPhi₁) (leftExteriorDiff₂ N cfg.zetaPhi₁)
          (leftExteriorDiff₁ N cfg.zetaPsi₁) (leftExteriorDiff₂ N cfg.zetaPsi₁)
          ⟨0, by omega⟩ ⟨N - 1, by omega⟩ kx u .phi₁ .psi₁ ∧
        IsScmInterfaceAt w.core w.halfSpace₂ (coreDiffMatrix₁ N w.halfThickness)
          (rightExteriorDiff₁ N cfg.zetaPhi₂) (rightExteriorDiff₂ N cfg.zetaPhi₂)
          (rightExteriorDiff₁ N cfg.zetaPsi₂) (rightExteriorDiff₂ N cfg.zetaPsi₂)
          ⟨N - 1, by omega⟩ ⟨0, by omega⟩ kx u .phi₂ .psi₂ ∧
        IsScmInfinityDirichlet (by omega : 0 < N) u := by
  rw [funext_iff, Prod.forall, isScmGoverningCollocation_iff, isScmInterfaceAt_iff,
    isScmInterfaceAt_iff, isScmInfinityDirichlet_iff]
  simp only [Pi.zero_apply]
  let i₀ : Fin N := ⟨0, by omega⟩; let iLast : Fin N := ⟨N - 1, by omega⟩
  have hi₀_ne : i₀.val ≠ N - 1 := by dsimp [i₀]; omega
  have hiLast_ne : iLast.val ≠ 0 := by dsimp [iLast]; omega
  refine ⟨fun h ↦ ⟨⟨fun k hk0 hkN ↦ by simpa [scmQuadPencil_row, hk0.ne', hkN.ne] using h .phi₁ k,
      fun k hk0 hkN ↦ by simpa [scmQuadPencil_row, hk0.ne', hkN.ne] using h .psi₁ k,
      fun k hk0 hkN ↦ by simpa [scmQuadPencil_row, hk0.ne', hkN.ne] using h .ux k,
      fun k hk0 hkN ↦ by simpa [scmQuadPencil_row, hk0.ne', hkN.ne] using h .uy k,
      fun k hk0 hkN ↦ by simpa [scmQuadPencil_row, hk0.ne', hkN.ne] using h .phi₂ k,
      fun k hk0 hkN ↦ by simpa [scmQuadPencil_row, hk0.ne', hkN.ne] using h .psi₂ k⟩,
    ⟨by simpa [scmQuadPencil_row, iLast] using h .phi₁ iLast,
      by simpa [scmQuadPencil_row, iLast] using h .psi₁ iLast,
      by simpa [scmQuadPencil_row, i₀] using h .ux i₀,
      by simpa [scmQuadPencil_row, i₀] using h .uy i₀⟩,
    ⟨by simpa [scmQuadPencil_row, i₀] using h .phi₂ i₀,
      by simpa [scmQuadPencil_row, i₀] using h .psi₂ i₀,
      by simpa [scmQuadPencil_row, iLast, hiLast_ne] using h .ux iLast,
      by simpa [scmQuadPencil_row, iLast, hiLast_ne] using h .uy iLast⟩,
    ⟨by simpa [scmQuadPencil_row, i₀, hi₀_ne] using h .phi₁ i₀,
      by simpa [scmQuadPencil_row, i₀, hi₀_ne] using h .psi₁ i₀,
      by simpa [scmQuadPencil_row, iLast, hiLast_ne] using h .phi₂ iLast,
      by simpa [scmQuadPencil_row, iLast, hiLast_ne] using h .psi₂ iLast⟩⟩, ?_⟩
  rintro ⟨⟨hgPhi₁, hgPsi₁, hgUx, hgUy, hgPhi₂, hgPsi₂⟩,
    ⟨hlNS, hlSS, hlTD, hlND⟩, ⟨huNS, huSS, huTD, huND⟩, ⟨hdPhi₁, hdPsi₁, hdPhi₂, hdPsi₂⟩⟩ s k
  rw [scmQuadPencil_row]; cases s <;> dsimp only
  · split_ifs with hkN hk0
    · exact hlNS
    · exact hdPhi₁
    · exact hgPhi₁ k (Nat.pos_of_ne_zero hk0) (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt k.isLt) hkN)
  · split_ifs with hkN hk0
    · exact hlSS
    · exact hdPsi₁
    · exact hgPsi₁ k (Nat.pos_of_ne_zero hk0) (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt k.isLt) hkN)
  · split_ifs with hk0 hkN
    · exact hlTD
    · exact huTD
    · exact hgUx k (Nat.pos_of_ne_zero hk0) (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt k.isLt) hkN)
  · split_ifs with hk0 hkN
    · exact hlND
    · exact huND
    · exact hgUy k (Nat.pos_of_ne_zero hk0) (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt k.isLt) hkN)
  · split_ifs with hk0 hkN
    · exact huNS
    · exact hdPhi₂
    · exact hgPhi₂ k (Nat.pos_of_ne_zero hk0) (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt k.isLt) hkN)
  · split_ifs with hk0 hkN
    · exact huSS
    · exact hdPsi₂
    · exact hgPsi₂ k (Nat.pos_of_ne_zero hk0) (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt k.isLt) hkN)

/-- Unconditional infinity-node vanishing (`3 ≤ N`): the Dirichlet zero boundary rows at infinity
force every collocation kernel vector `u` to vanish at all four infinity nodes for every `kx`. -/
theorem scmQuadPencil_infinity_nodes_eq_zero (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) {N : ℕ} (hN : 3 ≤ N) {kx : ℂ}
    {u : CollocationSlot × Fin N → ℂ}
    (hu : Matrix.quadPencilEval (scmL₂ w omega cfg N) (scmL₁ w omega cfg N) (scmL₀ w omega cfg N)
        kx *ᵥ u = 0) :
    u (.phi₁, ⟨0, by omega⟩) = 0 ∧ u (.psi₁, ⟨0, by omega⟩) = 0 ∧
      u (.phi₂, ⟨N - 1, by omega⟩) = 0 ∧ u (.psi₂, ⟨N - 1, by omega⟩) = 0 :=
  (isScmInfinityDirichlet_iff (by omega : 0 < N) u).mp
    ((scmQuadPencil_mulVec_eq_zero_iff w omega cfg hN kx u).mp hu).2.2.2

/-! ### `±k_x` Phase-Velocity Eigenmode Pairing Symmetry -/

/-- Parity sign `±1` induced by `k_x ↦ -k_x` on each `CollocationSlot`: `-1` on `(u_x, Ψ₁, Ψ₂)`
and `1` on `(φ₁, u_y, φ₂)`. -/
def scmParitySign : CollocationSlot → ℂ
  | .ux | .psi₁ | .psi₂ => -1
  | .phi₁ | .uy | .phi₂ => 1
/-- Definitional unfolding of `scmParitySign`. -/
lemma scmParitySign_def (s : CollocationSlot) : scmParitySign s =
    match s with
    | .ux | .psi₁ | .psi₂ => -1
    | .phi₁ | .uy | .phi₂ => 1 := by rfl
/-- Parity sign `scmParitySign .phi₁ = 1`. -/
@[simp, grind =] lemma scmParitySign_phi₁ : scmParitySign .phi₁ = 1 := by rw [scmParitySign_def]
/-- Parity sign `scmParitySign .psi₁ = -1`. -/
@[simp, grind =] lemma scmParitySign_psi₁ : scmParitySign .psi₁ = -1 := by rw [scmParitySign_def]
/-- Parity sign `scmParitySign .ux = -1`. -/
@[simp, grind =] lemma scmParitySign_ux : scmParitySign .ux = -1 := by rw [scmParitySign_def]
/-- Parity sign `scmParitySign .uy = 1`. -/
@[simp, grind =] lemma scmParitySign_uy : scmParitySign .uy = 1 := by rw [scmParitySign_def]
/-- Parity sign `scmParitySign .phi₂ = 1`. -/
@[simp, grind =] lemma scmParitySign_phi₂ : scmParitySign .phi₂ = 1 := by rw [scmParitySign_def]
/-- Parity sign `scmParitySign .psi₂ = -1`. -/
@[simp, grind =] lemma scmParitySign_psi₂ : scmParitySign .psi₂ = -1 := by rw [scmParitySign_def]

private lemma scmParitySign_mul_self (s : CollocationSlot) :
    scmParitySign s * scmParitySign s = 1 := by cases s <;> norm_num
private lemma scmParitySign_ne_zero (s : CollocationSlot) : scmParitySign s ≠ 0 := by
  cases s <;> norm_num

/-- Parity involution acting slotwise on a `6N`-vector `u` by `scmParitySign`. -/
def scmParityVec {N : ℕ} (u : CollocationSlot × Fin N → ℂ) : CollocationSlot × Fin N → ℂ :=
  fun p ↦ scmParitySign p.1 * u p
/-- Definitional unfolding of `scmParityVec`. -/
lemma scmParityVec_def {N : ℕ} (u : CollocationSlot × Fin N → ℂ) :
    scmParityVec u = fun p ↦ scmParitySign p.1 * u p := by rfl
/-- Entrywise evaluation of `scmParityVec`. -/
@[simp, grind =] lemma scmParityVec_apply {N : ℕ} (u : CollocationSlot × Fin N → ℂ)
    (p : CollocationSlot × Fin N) : scmParityVec u p = scmParitySign p.1 * u p := by rfl

/-- Involution identity `scmParityVec (scmParityVec u) = u`. -/
@[simp, grind =] theorem scmParityVec_scmParityVec {N : ℕ} (u : CollocationSlot × Fin N → ℂ) :
    scmParityVec (scmParityVec u) = u := by
  ext p; rw [scmParityVec_apply, scmParityVec_apply, ← mul_assoc, scmParitySign_mul_self, one_mul]

/-- Zero-kernel characterization `scmParityVec u = 0 ↔ u = 0`. -/
@[simp, grind =] theorem scmParityVec_eq_zero_iff {N : ℕ} (u : CollocationSlot × Fin N → ℂ) :
    scmParityVec u = 0 ↔ u = 0 := by
  rw [funext_iff, funext_iff]; simp only [Pi.zero_apply, scmParityVec_apply, mul_eq_zero]
  exact forall_congr' fun p ↦ or_iff_right (scmParitySign_ne_zero p.1)

/-- Non-vanishing equivalence `scmParityVec u ≠ 0 ↔ u ≠ 0`. -/
theorem scmParityVec_ne_zero_iff {N : ℕ} (u : CollocationSlot × Fin N → ℂ) :
    scmParityVec u ≠ 0 ↔ u ≠ 0 := (scmParityVec_eq_zero_iff u).not

private lemma collocSlice_scmParityVec {N : ℕ} (u : CollocationSlot × Fin N → ℂ)
    (s : CollocationSlot) : collocSlice (scmParityVec u) s = scmParitySign s • collocSlice u s := by
  ext k; rfl

/-- Exact `±k_x` parity equivariance of the merged `6N × 6N` collocation quadratic pencil. -/
theorem scmQuadPencil_mulVec_neg_kx_parity (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) {N : ℕ} (kx : ℂ) (u : CollocationSlot × Fin N → ℂ) :
    Matrix.quadPencilEval (scmL₂ w omega cfg N) (scmL₁ w omega cfg N) (scmL₀ w omega cfg N)
        (-kx) *ᵥ scmParityVec u =
      scmParityVec (Matrix.quadPencilEval (scmL₂ w omega cfg N) (scmL₁ w omega cfg N)
        (scmL₀ w omega cfg N) kx *ᵥ u) := by
  ext ⟨s, k⟩
  rw [scmParityVec_apply, scmQuadPencil_row, scmQuadPencil_row]
  simp only [collocSlice_scmParityVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  cases s <;> dsimp only <;> split_ifs <;>
    simp only [scmParitySign_phi₁, scmParitySign_psi₁, scmParitySign_ux, scmParitySign_uy,
      scmParitySign_phi₂, scmParitySign_psi₂, normalStressJumpExpr_apply,
      shearStressJumpExpr_apply, tangentialDispJumpExpr_apply, normalDispJumpExpr_apply,
      waveguideMotionXExpr_apply, waveguideMotionYExpr_apply, halfSpaceLongitudinalExpr_apply,
      halfSpaceShearExpr_apply] <;> ring

/-- Kernel equivalence under `(k_x, u) ↔ (-k_x, scmParityVec u)`. -/
theorem scmQuadPencil_mulVec_eq_zero_neg_iff (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) {N : ℕ} (kx : ℂ) (u : CollocationSlot × Fin N → ℂ) :
    Matrix.quadPencilEval (scmL₂ w omega cfg N) (scmL₁ w omega cfg N) (scmL₀ w omega cfg N)
        (-kx) *ᵥ scmParityVec u = 0 ↔
      Matrix.quadPencilEval (scmL₂ w omega cfg N) (scmL₁ w omega cfg N) (scmL₀ w omega cfg N)
        kx *ᵥ u = 0 := by
  rw [scmQuadPencil_mulVec_neg_kx_parity w omega cfg kx u, scmParityVec_eq_zero_iff]

/-- Exact `±k_x` pairing of nontrivial collocation eigenvectors. -/
theorem exists_mulVec_eq_zero_scmQuadPencil_neg_iff (w : SandwichedWaveguide) (omega : ℝ)
    (cfg : ExteriorPathScalings) (N : ℕ) (kx : ℂ) :
    (∃ u : CollocationSlot × Fin N → ℂ, u ≠ 0 ∧
        Matrix.quadPencilEval (scmL₂ w omega cfg N) (scmL₁ w omega cfg N)
          (scmL₀ w omega cfg N) (-kx) *ᵥ u = 0) ↔
      (∃ u : CollocationSlot × Fin N → ℂ, u ≠ 0 ∧
        Matrix.quadPencilEval (scmL₂ w omega cfg N) (scmL₁ w omega cfg N)
          (scmL₀ w omega cfg N) kx *ᵥ u = 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, hker⟩
    refine ⟨scmParityVec u, (scmParityVec_ne_zero_iff u).mpr hu, ?_⟩
    have h0 : Matrix.quadPencilEval (scmL₂ w omega cfg N) (scmL₁ w omega cfg N)
        (scmL₀ w omega cfg N) (-(-kx)) *ᵥ scmParityVec u = 0 :=
      (scmQuadPencil_mulVec_eq_zero_neg_iff w omega cfg (-kx) u).mpr hker
    simpa only [neg_neg] using h0
  · rintro ⟨u, hu, hker⟩
    exact ⟨scmParityVec u, (scmParityVec_ne_zero_iff u).mpr hu,
      (scmQuadPencil_mulVec_eq_zero_neg_iff w omega cfg kx u).mpr hker⟩

/-- Reversal of phase velocity under `k_x ↦ -k_x`: `c_{ph}(ω, -k_x) = -c_{ph}(ω, k_x)`. -/
theorem phaseVelocity_neg (omega : ℝ) (kx : ℂ) :
    phaseVelocity omega (-kx) = -phaseVelocity omega kx := by
  rw [phaseVelocity_apply, phaseVelocity_apply, Complex.neg_re, div_neg]

private lemma iteratedDeriv_two_neg (f : ℝ → ℂ) (y : ℝ) :
    iteratedDeriv 2 (-f) y = -iteratedDeriv 2 f y := by
  have hd1 : deriv (-f) = -deriv f := funext fun _ ↦ deriv.neg
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hd1,
    iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]; exact deriv.neg

private lemma isWaveguideMotion_neg_kx_iff (m : ElasticMedium) (omega : ℝ) (kx : ℂ)
    (ux uy : ℝ → ℂ) (y : ℝ) :
    IsWaveguideMotion m omega (-kx) (-ux) uy y ↔ IsWaveguideMotion m omega kx ux uy y := by
  rw [isWaveguideMotion_iff, isWaveguideMotion_iff, isWaveguideMotionX_iff, isWaveguideMotionX_iff,
    isWaveguideMotionY_iff, isWaveguideMotionY_iff, Pi.neg_apply, deriv.neg, iteratedDeriv_two_neg,
    waveguideMotionXExpr_apply, waveguideMotionXExpr_apply, waveguideMotionYExpr_apply,
    waveguideMotionYExpr_apply]
  have hx : (m.rho * omega ^ 2 : ℂ) * (-ux y) - (m.lam + 2 * m.mu : ℂ) * (-kx) ^ 2 * (-ux y) +
      (m.lam + m.mu : ℂ) * Complex.I * (-kx) * deriv uy y + (m.mu : ℂ) * (-iteratedDeriv 2 ux y) =
      -((m.rho * omega ^ 2 : ℂ) * ux y - (m.lam + 2 * m.mu : ℂ) * kx ^ 2 * ux y +
        (m.lam + m.mu : ℂ) * Complex.I * kx * deriv uy y +
        (m.mu : ℂ) * iteratedDeriv 2 ux y) := by ring
  have hy : (m.rho * omega ^ 2 : ℂ) * uy y - (m.mu : ℂ) * (-kx) ^ 2 * uy y +
      (m.lam + m.mu : ℂ) * Complex.I * (-kx) * (-deriv ux y) +
      (m.lam + 2 * m.mu : ℂ) * iteratedDeriv 2 uy y =
      (m.rho * omega ^ 2 : ℂ) * uy y - (m.mu : ℂ) * kx ^ 2 * uy y +
        (m.lam + m.mu : ℂ) * Complex.I * kx * deriv ux y +
        (m.lam + 2 * m.mu : ℂ) * iteratedDeriv 2 uy y := by ring
  rw [hx, hy, neg_eq_zero]

private lemma isInterfaceContinuity_neg_kx_iff (mc mh : ElasticMedium) (kx : ℂ)
    (ux uy phi psi : ℝ → ℂ) (yj : ℝ) :
    IsInterfaceContinuity mc mh (-kx) (-ux) uy phi (-psi) yj ↔
      IsInterfaceContinuity mc mh kx ux uy phi psi yj := by
  rw [isInterfaceContinuity_iff, isInterfaceContinuity_iff, Pi.neg_apply, Pi.neg_apply,
    deriv.neg, deriv.neg, iteratedDeriv_two_neg, normalStressJumpExpr_apply,
    normalStressJumpExpr_apply, shearStressJumpExpr_apply, shearStressJumpExpr_apply,
    tangentialDispJumpExpr_apply, tangentialDispJumpExpr_apply, normalDispJumpExpr_apply,
    normalDispJumpExpr_apply]
  have h1 : (mc.lam + 2 * mc.mu : ℂ) * deriv uy yj + (mc.lam : ℂ) * Complex.I * (-kx) * (-ux yj) +
      (mh.lam : ℂ) * (-kx) ^ 2 * phi yj - (mh.lam + 2 * mh.mu : ℂ) * iteratedDeriv 2 phi yj -
      2 * (mh.mu : ℂ) * Complex.I * (-kx) * (-deriv psi yj) =
      (mc.lam + 2 * mc.mu : ℂ) * deriv uy yj + (mc.lam : ℂ) * Complex.I * kx * ux yj +
        (mh.lam : ℂ) * kx ^ 2 * phi yj - (mh.lam + 2 * mh.mu : ℂ) * iteratedDeriv 2 phi yj -
        2 * (mh.mu : ℂ) * Complex.I * kx * deriv psi yj := by ring
  have h2 : (mc.mu : ℂ) * (Complex.I * (-kx) * uy yj + (-deriv ux yj)) -
      (mh.mu : ℂ) * (2 * Complex.I * (-kx) * deriv phi yj - (-kx) ^ 2 * (-psi yj) -
        (-iteratedDeriv 2 psi yj)) =
      -((mc.mu : ℂ) * (Complex.I * kx * uy yj + deriv ux yj) -
        (mh.mu : ℂ) * (2 * Complex.I * kx * deriv phi yj - kx ^ 2 * psi yj -
          iteratedDeriv 2 psi yj)) := by ring
  have h3 : -ux yj - Complex.I * (-kx) * phi yj + (-deriv psi yj) =
      -(ux yj - Complex.I * kx * phi yj + deriv psi yj) := by ring
  have h4 : uy yj - deriv phi yj - Complex.I * (-kx) * (-psi yj) =
      uy yj - deriv phi yj - Complex.I * kx * psi yj := by ring
  rw [h1, h2, h3, h4, neg_eq_zero, neg_eq_zero]

/-- Exact `±k_x` symmetry of the continuous sandwiched waveguide boundary-value problem
`IsSandwichedBVP`: `(k_x, u_x, u_y, φ₁, Ψ₁, φ₂, Ψ₂)` solves the BVP iff
`(-k_x, -u_x, u_y, φ₁, -Ψ₁, φ₂, -Ψ₂)` solves the BVP. -/
theorem isSandwichedBVP_neg_kx_iff (w : SandwichedWaveguide) (omega : ℝ) (kx : ℂ)
    (ux uy phi₁ psi₁ phi₂ psi₂ : ℝ → ℂ) :
    IsSandwichedBVP w omega (-kx) (-ux) uy phi₁ (-psi₁) phi₂ (-psi₂) ↔
      IsSandwichedBVP w omega kx ux uy phi₁ psi₁ phi₂ psi₂ := by
  rw [isSandwichedBVP_iff, isSandwichedBVP_iff]
  have hlong : ∀ m phi y, IsHalfSpaceLongitudinalODE m omega (-kx) phi y ↔
      IsHalfSpaceLongitudinalODE m omega kx phi y := fun m phi y ↦ by
    simp only [isHalfSpaceLongitudinalODE_iff, halfSpaceLongitudinalExpr_apply, neg_sq]
  have hshear : ∀ m psi y, IsHalfSpaceShearODE m omega (-kx) (-psi) y ↔
      IsHalfSpaceShearODE m omega kx psi y := fun m psi y ↦ by
    rw [isHalfSpaceShearODE_neg_iff]
    simp only [isHalfSpaceShearODE_iff, halfSpaceShearExpr_apply, neg_sq]
  refine and_congr (forall₂_congr fun y _ ↦ isWaveguideMotion_neg_kx_iff w.core omega kx ux uy y)
    (and_congr (forall₂_congr fun y _ ↦ and_congr (hlong _ _ _) (hshear _ _ _))
      (and_congr (forall₂_congr fun y _ ↦ and_congr (hlong _ _ _) (hshear _ _ _))
        (and_congr (isInterfaceContinuity_neg_kx_iff _ _ kx ux uy phi₁ psi₁ _)
          (isInterfaceContinuity_neg_kx_iff _ _ kx ux uy phi₂ psi₂ _))))

end Papers.arxiv_2306_10064
