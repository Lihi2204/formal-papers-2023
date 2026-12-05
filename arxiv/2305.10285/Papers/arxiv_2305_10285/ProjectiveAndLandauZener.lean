module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelkader El Makouri, Abdallah Slaoui,
   Rachid Ahl Laamara, "Monitored non-adiabatic and coherent-controlled quantum unital Otto heat
   engines: First four cumulants", arXiv:2305.10285 (v1), https://arxiv.org/abs/2305.10285v1, DOI:
   https://doi.org/10.1103/PhysRevE.108.044114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_10285/README.md.
-/

public import Papers.arxiv_2305_10285.Defs
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Projective Channels, Bloch-Sphere Entropy, and the Landau–Zener Model

Formalizes Appendices B–D of El Makouri, Slaoui, and Ahl Laamara (`arXiv:2305.10285v1`):

1. **Appendix B (Eqs. 959–995)**: For any two-projector qubit Kraus channel
   `projChannel ψ₁ ψ₂` with `ketProj ψ₁ + ketProj ψ₂ = 1`, we prove the flip probability
   satisfies `θ = p₁ (1 - p₁) + p₂ (1 - p₂) = 2 p₁ (1 - p₁)` and `0 ≤ θ ≤ 1 / 2`, saturating
   at `1 / 2` iff `p₁ = 1 / 2`.
2. **Appendix C (Eqs. 996–1036)**: For `σ₁, σ₂` Pauli channels (`p₀ = p₃ = 0, p₁ + p₂ = 1`),
   diagonal thermal states have their populations swapped with conserved
   `Matrix.vonNeumannEntropy` and energy exchange `2 ν₂ (2 p - 1) = 2 ν₂ tanh(β ν₁)`. For
   arbitrary Bloch-sphere states `blochDensity vx vy vz`, we compute the post-channel state, exact
   eigenvalues `(1 ± r) / 2`, and von Neumann entropy, proving entropy conservation holds on
   coherent states (`0 < vx^2 + vy^2`) iff `p₁ = 0 ∨ p₂ = 0`.
3. **Appendix D (Eqs. 1037–1097 & `WMWUM.pdf`)**: Defines the Landau–Zener unitaries
   `lzUnitaryU`, `lzUnitaryV` and the measurement channel `lzChannel`, proves `δ = ζ`,
   `θ = sin² α / 2`, and the monitored averages, computes `unmonitoredQM_eq_literal` for literal
   Eq. (1040), exhibits `erratum_eq1076_counterexample`, and defines the adjoint-convention
   repaired unitaries `lzUnitaryU_repaired`, `lzUnitaryV_repaired` reproducing Eq. (1076) verbatim
   (`unmonitoredQM_repaired_eq`), matching the `δ = 0` monitored limit, and exhibiting strictly
   positive extracted work and near-unit efficiency at equal gaps `ν₁ = ν₂` with `δ ≥ 1 / 2`.

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* `Papers.arxiv_2305_10285.ketProj`, `Papers.arxiv_2305_10285.projChannel`,
  `Papers.arxiv_2305_10285.thetaOf_projChannel_eq_p_sum`,
  `Papers.arxiv_2305_10285.thetaOf_projChannel_eq_two_mul`,
  `Papers.arxiv_2305_10285.thetaOf_projChannel_bounds`
* `Papers.arxiv_2305_10285.pauliFlip_diagonal_eq`,
  `Papers.arxiv_2305_10285.pauliFlip_gibbs_energy_change`,
  `Papers.arxiv_2305_10285.erratum_eq1018_counterexample`,
  `Papers.arxiv_2305_10285.blochDensity`,
  `Papers.arxiv_2305_10285.isDensityMatrix_blochDensity_iff`,
  `Papers.arxiv_2305_10285.pauliFlip_blochDensity_eq`,
  `Papers.arxiv_2305_10285.blochDensity_vonNeumannEntropy`,
  `Papers.arxiv_2305_10285.pauliFlip_blochDensity_vonNeumannEntropy_eq_iff`
* `Papers.arxiv_2305_10285.lzUnitaryU`, `Papers.arxiv_2305_10285.lzUnitaryV`,
  `Papers.arxiv_2305_10285.lzChannel`, `Papers.arxiv_2305_10285.thetaOf_lzChannel`,
  `Papers.arxiv_2305_10285.lz_monitored_averages`,
  `Papers.arxiv_2305_10285.unmonitoredQM_eq_literal`,
  `Papers.arxiv_2305_10285.erratum_eq1076_counterexample`,
  `Papers.arxiv_2305_10285.lzUnitaryU_repaired`,
  `Papers.arxiv_2305_10285.lzUnitaryV_repaired`,
  `Papers.arxiv_2305_10285.unmonitoredQM_repaired_eq`,
  `Papers.arxiv_2305_10285.unmonitoredW_repaired_pos_at_equal_gap`

## Source correspondence
* `ElMakouri-Slaoui-AhlLaamara.tex` Appendices B–D (lines 959–1097) and Figure 9 (`WMWUM.pdf`).
* Appendix C Eq. (1018) writes `2 ν₂ (1 - 2 p)` for `Tr[(E(ρ_th) - ρ_th) H₂]` with
  `H₂ = ν₂(|+⟩⟨+| - |-⟩⟨-|)` and `ρ_th = diag(1 - p, p)`, flipping the sign of the exact
  value `2 ν₂ (2 p - 1) = 2 ν₂ tanh(β ν₁)`; see `erratum_eq1018_counterexample`.
* Appendix D Eq. (1076) writes `+2 √(δ(1-δ)) cos α cos(φ + χ)`, whereas literal Eq. (1040)
  with Eqs. (1048)–(1052) produces `-2 √(δ(1-δ)) cos α cos(φ - χ)` (`unmonitoredQM_eq_literal`,
  `erratum_eq1076_counterexample`). Using `lzUnitaryU_repaired = (lzUnitaryU)ᴴ` reproduces
  Eq. (1076) verbatim and matches Figure 9 (`WMWUM.pdf`) panels (a)–(f).
-/

public section

noncomputable section

open Matrix Complex
open scoped ComplexOrder

namespace Papers.arxiv_2305_10285

/-! ### Appendix B: Bound `0 ≤ θ ≤ 1 / 2` for two-projector unital channels -/

/-- Rank-1 ket projector `|ψ⟩⟨ψ|` for `ψ : Fin 2 → ℂ`. -/
def ketProj (ψ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec ψ (star ψ)

lemma ketProj_def (ψ : Fin 2 → ℂ) : ketProj ψ = Matrix.vecMulVec ψ (star ψ) := by
  rw [ketProj]

@[simp]
lemma ketProj_apply (ψ : Fin 2 → ℂ) (i j : Fin 2) : ketProj ψ i j = ψ i * star (ψ j) := by
  rw [ketProj_def, Matrix.vecMulVec_apply]; rfl

lemma isHermitian_ketProj (ψ : Fin 2 → ℂ) : (ketProj ψ).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, star_mul]

lemma posSemidef_ketProj (ψ : Fin 2 → ℂ) : (ketProj ψ).PosSemidef := by
  rw [ketProj_def]
  exact Matrix.posSemidef_vecMulVec_self_star ψ

private lemma colUnitary_mul_conjTranspose (ψ₁ ψ₂ : Fin 2 → ℂ) :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then ψ₁ i else ψ₂ i
    W * Wᴴ = ketProj ψ₁ + ketProj ψ₂ := by
  intro W
  ext i j
  simp [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-- Two-projector completeness `|ψ₁⟩⟨ψ₁| + |ψ₂⟩⟨ψ₂| = 1` implies `{ψ₁, ψ₂}` is orthonormal. -/
lemma orthonormal_of_ketProj_add_eq_one {ψ₁ ψ₂ : Fin 2 → ℂ} (hsum : ketProj ψ₁ + ketProj ψ₂ = 1) :
    dotProduct (star ψ₁) ψ₁ = 1 ∧ dotProduct (star ψ₂) ψ₂ = 1 ∧
      dotProduct (star ψ₁) ψ₂ = 0 := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then ψ₁ i else ψ₂ i
  have hW : W * star W = 1 := by
    rw [star_eq_conjTranspose, colUnitary_mul_conjTranspose, hsum]
  have hWm : W ∈ Matrix.unitaryGroup (Fin 2) ℂ := Matrix.mem_unitaryGroup_iff.mpr hW
  have hW' : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hWm
  have h00 := congrFun₂ hW' 0 0
  have h11 := congrFun₂ hW' 1 1
  have h01 := congrFun₂ hW' 0 1
  simp only [W, star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
    Fin.reduceEq] at h00 h11 h01
  refine ⟨?_, ?_, ?_⟩
  · simpa [dotProduct, Fin.sum_univ_two] using h00
  · simpa [dotProduct, Fin.sum_univ_two] using h11
  · simpa [dotProduct, Fin.sum_univ_two] using h01

/-- Any orthonormal pair `{ψ₁, ψ₂}` in `Fin 2 → ℂ` satisfies `|ψ₁⟩⟨ψ₁| + |ψ₂⟩⟨ψ₂| = 1`. -/
lemma ketProj_add_eq_one_of_orthonormal {ψ₁ ψ₂ : Fin 2 → ℂ}
    (h1 : dotProduct (star ψ₁) ψ₁ = 1) (h2 : dotProduct (star ψ₂) ψ₂ = 1)
    (h12 : dotProduct (star ψ₁) ψ₂ = 0) : ketProj ψ₁ + ketProj ψ₂ = 1 := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then ψ₁ i else ψ₂ i
  have hW' : star W * W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [W, star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte]
    · simpa [dotProduct, Fin.sum_univ_two] using h1
    · simpa [dotProduct, Fin.sum_univ_two] using h12
    · have h21 := congrArg star h12
      simp only [dotProduct, Fin.sum_univ_two, star_add, star_mul, star_zero] at h21
      simpa [dotProduct, Fin.sum_univ_two] using h21
    · simpa [dotProduct, Fin.sum_univ_two] using h2
  have hWm : W ∈ Matrix.unitaryGroup (Fin 2) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hW'
  have hW : W * star W = 1 := Matrix.mem_unitaryGroup_iff.mp hWm
  rw [← colUnitary_mul_conjTranspose, ← star_eq_conjTranspose]
  exact hW

lemma ketProj_mul_ketProj {ψ : Fin 2 → ℂ} (hψ : dotProduct (star ψ) ψ = 1) :
    ketProj ψ * ketProj ψ = ketProj ψ := by
  ext i j
  rw [Matrix.mul_apply, ketProj_apply]
  have hsum : ∑ k : Fin 2, ketProj ψ i k * ketProj ψ k j =
      ψ i * (dotProduct (star ψ) ψ) * star (ψ j) := by
    simp only [ketProj_apply, dotProduct, Fin.sum_univ_two, Pi.star_apply]
    ring
  rw [hsum, hψ, mul_one]

/-- Two-projector quantum measurement channel `Φ(X) = π₁ X π₁ + π₂ X π₂`. -/
def projChannel (ψ₁ ψ₂ : Fin 2 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.krausChannel ![ketProj ψ₁, ketProj ψ₂]

lemma projChannel_def (ψ₁ ψ₂ : Fin 2 → ℂ) :
    projChannel ψ₁ ψ₂ = Matrix.krausChannel ![ketProj ψ₁, ketProj ψ₂] := by
  rw [projChannel]

lemma projChannel_apply (ψ₁ ψ₂ : Fin 2 → ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    projChannel ψ₁ ψ₂ X = ketProj ψ₁ * X * ketProj ψ₁ + ketProj ψ₂ * X * ketProj ψ₂ := by
  rw [projChannel_def, Matrix.krausChannel_apply, Fin.sum_univ_two]
  simp [(isHermitian_ketProj ψ₁).eq, (isHermitian_ketProj ψ₂).eq]

/-- When `π₁ + π₂ = 1`, `projChannel ψ₁ ψ₂` is a quantum channel. -/
theorem isQuantumChannel_projChannel {ψ₁ ψ₂ : Fin 2 → ℂ} (hsum : ketProj ψ₁ + ketProj ψ₂ = 1) :
    Matrix.IsQuantumChannel (projChannel ψ₁ ψ₂) := by
  have ⟨h1, h2, _⟩ := orthonormal_of_ketProj_add_eq_one hsum
  refine Matrix.isQuantumChannel_krausChannel ?_
  rw [Fin.sum_univ_two]
  simp [(isHermitian_ketProj ψ₁).eq, (isHermitian_ketProj ψ₂).eq,
    ketProj_mul_ketProj h1, ketProj_mul_ketProj h2, hsum]

/-- When `π₁ + π₂ = 1`, `projChannel ψ₁ ψ₂` is unital (`Φ(1) = 1`). -/
theorem projChannel_one {ψ₁ ψ₂ : Fin 2 → ℂ} (hsum : ketProj ψ₁ + ketProj ψ₂ = 1) :
    projChannel ψ₁ ψ₂ 1 = 1 := by
  have ⟨h1, h2, _⟩ := orthonormal_of_ketProj_add_eq_one hsum
  rw [projChannel_apply, Matrix.mul_one, Matrix.mul_one,
    ketProj_mul_ketProj h1, ketProj_mul_ketProj h2, hsum]

private lemma norm_unitary_mulVec_sq (B₂ : Matrix.unitaryGroup (Fin 2) ℂ) {ψ : Fin 2 → ℂ}
    (hψ : dotProduct (star ψ) ψ = 1) :
    ‖(B₂.1ᴴ *ᵥ ψ) 0‖ ^ 2 + ‖(B₂.1ᴴ *ᵥ ψ) 1‖ ^ 2 = 1 := by
  let v := B₂.1ᴴ *ᵥ ψ
  have hstar : star (B₂.1ᴴ *ᵥ ψ) = star ψ ᵥ* B₂.1 := by
    ext i
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  have hvm : star ψ ᵥ* B₂.1 ᵥ* B₂.1ᴴ = star ψ := by
    have hB := unitary_mul_conjTranspose B₂
    ext j
    have hb0 := congrFun₂ hB 0 j
    have hb1 := congrFun₂ hB 1 j
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two] at hb0 hb1 ⊢
    calc
      (star ψ 0 * B₂.1 0 0 + star ψ 1 * B₂.1 1 0) * B₂.1ᴴ 0 j +
          (star ψ 0 * B₂.1 0 1 + star ψ 1 * B₂.1 1 1) * B₂.1ᴴ 1 j
          = star ψ 0 * (B₂.1 0 0 * B₂.1ᴴ 0 j + B₂.1 0 1 * B₂.1ᴴ 1 j) +
              star ψ 1 * (B₂.1 1 0 * B₂.1ᴴ 0 j + B₂.1 1 1 * B₂.1ᴴ 1 j) := by ring
      _ = star ψ 0 * (if (0 : Fin 2) = j then 1 else 0) +
              star ψ 1 * (if (1 : Fin 2) = j then 1 else 0) := by rw [hb0, hb1]
      _ = star ψ j := by fin_cases j <;> simp
  have hv : dotProduct (star v) v = 1 := by
    change dotProduct (star (B₂.1ᴴ *ᵥ ψ)) (B₂.1ᴴ *ᵥ ψ) = 1
    rw [hstar, Matrix.dotProduct_mulVec, hvm, hψ]
  have hre := congrArg Complex.re hv
  have hterm (k : Fin 2) : Complex.re (star (v k) * v k) = ‖v k‖ ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.add_re, Complex.one_re] at hre
  rw [hterm 0, hterm 1] at hre
  exact hre

/-- Appendix B Eq. (966): `θ = |⟨-|ψ₁⟩|² |⟨ψ₁|+⟩|² + |⟨-|ψ₂⟩|² |⟨ψ₂|+⟩|²`. -/
theorem thetaOf_projChannel_eq_inner (B₂ : Matrix.unitaryGroup (Fin 2) ℂ) (ψ₁ ψ₂ : Fin 2 → ℂ) :
    thetaOf B₂ (projChannel ψ₁ ψ₂) =
      ‖(B₂.1ᴴ *ᵥ ψ₁) 1‖ ^ 2 * ‖(B₂.1ᴴ *ᵥ ψ₁) 0‖ ^ 2 +
        ‖(B₂.1ᴴ *ᵥ ψ₂) 1‖ ^ 2 * ‖(B₂.1ᴴ *ᵥ ψ₂) 0‖ ^ 2 := by
  rw [thetaOf_def, projChannel_def, transProbChannel_kraus, Fin.sum_univ_two]
  have hterm (ψ : Fin 2 → ℂ) :
      ‖(B₂.1ᴴ * ketProj ψ * B₂.1) 1 0‖ ^ 2 = ‖(B₂.1ᴴ *ᵥ ψ) 1‖ ^ 2 * ‖(B₂.1ᴴ *ᵥ ψ) 0‖ ^ 2 := by
    have hent : (B₂.1ᴴ * ketProj ψ * B₂.1) 1 0 = (B₂.1ᴴ *ᵥ ψ) 1 * star ((B₂.1ᴴ *ᵥ ψ) 0) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, ketProj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, star_add, star_mul, star_star]
      ring
    rw [hent, norm_mul, norm_star, mul_pow]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hterm]

/-- Appendix B Eqs. (970), (973–986): `p₁ + p₂ = 1`, `|⟨+|ψᵢ⟩|² = 1 - pᵢ`, and
`θ = p₁ (1 - p₁) + p₂ (1 - p₂)`. -/
theorem thetaOf_projChannel_eq_p_sum (B₂ : Matrix.unitaryGroup (Fin 2) ℂ) {ψ₁ ψ₂ : Fin 2 → ℂ}
    (hsum : ketProj ψ₁ + ketProj ψ₂ = 1) :
    let p₁ := ‖(B₂.1ᴴ *ᵥ ψ₁) 1‖ ^ 2
    let p₂ := ‖(B₂.1ᴴ *ᵥ ψ₂) 1‖ ^ 2
    ‖(B₂.1ᴴ *ᵥ ψ₁) 0‖ ^ 2 = 1 - p₁ ∧ ‖(B₂.1ᴴ *ᵥ ψ₂) 0‖ ^ 2 = 1 - p₂ ∧ p₂ = 1 - p₁ ∧
      thetaOf B₂ (projChannel ψ₁ ψ₂) = p₁ * (1 - p₁) + p₂ * (1 - p₂) := by
  have ⟨h1, h2, _⟩ := orthonormal_of_ketProj_add_eq_one hsum
  have hn1 := norm_unitary_mulVec_sq B₂ h1
  have hn2 := norm_unitary_mulVec_sq B₂ h2
  have hdiag : ‖(B₂.1ᴴ *ᵥ ψ₁) 1‖ ^ 2 + ‖(B₂.1ᴴ *ᵥ ψ₂) 1‖ ^ 2 = 1 := by
    have hmat : B₂.1ᴴ * (ketProj ψ₁ + ketProj ψ₂) * B₂.1 = 1 := by
      rw [hsum, Matrix.mul_one, unitary_conjTranspose_mul]
    have h11 := congrArg Complex.re (congrFun₂ hmat 1 1)
    have hsq (ψ : Fin 2 → ℂ) :
        Complex.re ((B₂.1ᴴ * ketProj ψ * B₂.1) 1 1) = ‖(B₂.1ᴴ *ᵥ ψ) 1‖ ^ 2 := by
      have hent : (B₂.1ᴴ * ketProj ψ * B₂.1) 1 1 = (B₂.1ᴴ *ᵥ ψ) 1 * star ((B₂.1ᴴ *ᵥ ψ) 1) := by
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_apply, ketProj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.conjTranspose_apply, star_add, star_mul, star_star]
        ring
      rw [hent, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Complex.add_re, hsq, hsq] at h11
    simpa using h11
  have h01 : ‖(B₂.1ᴴ *ᵥ ψ₁) 0‖ ^ 2 = 1 - ‖(B₂.1ᴴ *ᵥ ψ₁) 1‖ ^ 2 := by linarith
  have h02 : ‖(B₂.1ᴴ *ᵥ ψ₂) 0‖ ^ 2 = 1 - ‖(B₂.1ᴴ *ᵥ ψ₂) 1‖ ^ 2 := by linarith
  have hp2 : ‖(B₂.1ᴴ *ᵥ ψ₂) 1‖ ^ 2 = 1 - ‖(B₂.1ᴴ *ᵥ ψ₁) 1‖ ^ 2 := by linarith
  refine ⟨h01, h02, hp2, ?_⟩
  rw [thetaOf_projChannel_eq_inner, h01, h02]

/-- Appendix B Eq. (988): `θ = 2 p₁ (1 - p₁)`. -/
theorem thetaOf_projChannel_eq_two_mul (B₂ : Matrix.unitaryGroup (Fin 2) ℂ) {ψ₁ ψ₂ : Fin 2 → ℂ}
    (hsum : ketProj ψ₁ + ketProj ψ₂ = 1) :
    thetaOf B₂ (projChannel ψ₁ ψ₂) = 2 * ‖(B₂.1ᴴ *ᵥ ψ₁) 1‖ ^ 2 * (1 - ‖(B₂.1ᴴ *ᵥ ψ₁) 1‖ ^ 2) := by
  have ⟨_, _, hp2, hth⟩ := thetaOf_projChannel_eq_p_sum B₂ hsum
  rw [hth, hp2]
  ring

/-- Appendix B Eqs. (992–994): `0 ≤ θ ≤ 1 / 2`, with equality `θ = 1 / 2` iff `p₁ = 1 / 2`. -/
theorem thetaOf_projChannel_bounds (B₂ : Matrix.unitaryGroup (Fin 2) ℂ) {ψ₁ ψ₂ : Fin 2 → ℂ}
    (hsum : ketProj ψ₁ + ketProj ψ₂ = 1) :
    0 ≤ thetaOf B₂ (projChannel ψ₁ ψ₂) ∧ thetaOf B₂ (projChannel ψ₁ ψ₂) ≤ 1 / 2 ∧
      (thetaOf B₂ (projChannel ψ₁ ψ₂) = 1 / 2 ↔ ‖(B₂.1ᴴ *ᵥ ψ₁) 1‖ ^ 2 = 1 / 2) := by
  have ⟨h1, _, _⟩ := orthonormal_of_ketProj_add_eq_one hsum
  have hn1 := norm_unitary_mulVec_sq B₂ h1
  set p₁ : ℝ := ‖(B₂.1ᴴ *ᵥ ψ₁) 1‖ ^ 2
  have hp0 : 0 ≤ p₁ := sq_nonneg _
  have hp1 : p₁ ≤ 1 := by linarith [sq_nonneg ‖(B₂.1ᴴ *ᵥ ψ₁) 0‖]
  rw [thetaOf_projChannel_eq_two_mul B₂ hsum]
  refine ⟨by nlinarith, by nlinarith [sq_nonneg (1 - 2 * p₁)], ?_⟩
  have hid : 1 / 2 - 2 * p₁ * (1 - p₁) = (1 - 2 * p₁) ^ 2 / 2 := by ring
  constructor
  · intro heq
    have hsq : (1 - 2 * p₁) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hsq]
  · intro heq
    change 2 * p₁ * (1 - p₁) = 1 / 2
    rw [heq]; ring

/-! ### Appendix C: Work vs. heat for `σ₁, σ₂` Pauli channels and Bloch-sphere entropy -/

/-- Appendix C Eq. (1006): a `σ₁, σ₂` Pauli channel swaps diagonal populations `diag(1 - p, p)`
to `diag(p, 1 - p)`. -/
theorem pauliFlip_diagonal_eq {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hsum : p₁ + p₂ = 1)
    (p : ℝ) :
    pauliChannel 1 ![0, p₁, p₂, 0] (Matrix.diagonal ![(1 - p : ℂ), p]) =
      Matrix.diagonal ![(p : ℂ), 1 - p] := by
  have hp : ∀ i : Fin 4, 0 ≤ ![0, p₁, p₂, 0] i := by
    intro i; fin_cases i <;> simp [hp₁, hp₂]
  rw [pauliChannel_apply 1 hp]
  have h1 : ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
  simp only [Fin.sum_univ_four, rotatedPauli_def, h1, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Complex.ofReal_zero, zero_smul,
    zero_add, add_zero]
  have hσ1 : pauliMat 1 * Matrix.diagonal ![(1 - p : ℂ), p] * (pauliMat 1)ᴴ =
      Matrix.diagonal ![(p : ℂ), 1 - p] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliMat_one, TauCeti.pauli_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hσ2 : pauliMat 2 * Matrix.diagonal ![(1 - p : ℂ), p] * (pauliMat 2)ᴴ =
      Matrix.diagonal ![(p : ℂ), 1 - p] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliMat_two, TauCeti.pauli_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · linear_combination -(p : ℂ) * Complex.I_mul_I
    · linear_combination -((1 - (p : ℂ)) * Complex.I_mul_I)
  rw [hσ1, hσ2, ← add_smul, ← Complex.ofReal_add, hsum, Complex.ofReal_one, one_smul]

private lemma gibbsDensity_one_eq_diagonal (β ν₁ : ℝ) (hβ : β ≠ 0) :
    Matrix.gibbsDensity (twoLevelHam 1 ν₁) β⁻¹ =
      Matrix.diagonal ![(1 - gibbsPop β ν₁ 1 : ℂ), gibbsPop β ν₁ 1] := by
  have hp0 : (1 - (gibbsPop β ν₁ 1 : ℂ)) = (gibbsPop β ν₁ 0 : ℂ) := by
    exact_mod_cast (by linarith [gibbsPop_zero_add_one β ν₁] :
      1 - gibbsPop β ν₁ 1 = gibbsPop β ν₁ 0)
  rw [gibbsDensity_twoLevelHam 1 β ν₁ hβ]
  have h1 : ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
  rw [h1, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [-gibbsPop_zero, -gibbsPop_one, hp0]

/-- Applying `pauliChannel 1 ![0, p₁, p₂, 0]` to the Gibbs state swaps its populations. -/
theorem pauliFlip_gibbs_eq {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hsum : p₁ + p₂ = 1)
    (β ν₁ : ℝ) (hβ : β ≠ 0) :
    pauliChannel 1 ![0, p₁, p₂, 0] (Matrix.gibbsDensity (twoLevelHam 1 ν₁) β⁻¹) =
      Matrix.diagonal ![(gibbsPop β ν₁ 1 : ℂ), gibbsPop β ν₁ 0] := by
  have hp0 : (1 - (gibbsPop β ν₁ 1 : ℂ)) = (gibbsPop β ν₁ 0 : ℂ) := by
    exact_mod_cast (by linarith [gibbsPop_zero_add_one β ν₁] :
      1 - gibbsPop β ν₁ 1 = gibbsPop β ν₁ 0)
  rw [gibbsDensity_one_eq_diagonal β ν₁ hβ, pauliFlip_diagonal_eq hp₁ hp₂ hsum]
  ext i j; fin_cases i <;> fin_cases j <;> simp [-gibbsPop_zero, -gibbsPop_one, hp0]

/-- Exact energy change `Tr[(E(diag(1-p, p)) - diag(1-p, p)) H₂] = 2 ν₂ (2 p - 1)`. -/
theorem pauliFlip_diagonal_energy_change {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₁ + p₂ = 1) (p ν₂ : ℝ) :
    Complex.re ((pauliChannel 1 ![0, p₁, p₂, 0] (Matrix.diagonal ![(1 - p : ℂ), p]) -
      Matrix.diagonal ![(1 - p : ℂ), p]) * twoLevelHam 1 ν₂).trace = 2 * ν₂ * (2 * p - 1) := by
  rw [pauliFlip_diagonal_eq hp₁ hp₂ hsum, twoLevelHam_def, basisProj_def, basisProj_def]
  have h1 : ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
  rw [h1]
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  ring

/-- Gibbs-state energy change `Tr[(E(ρ₁) - ρ₁) H₂] = 2 ν₂ tanh(β ν₁)`. -/
theorem pauliFlip_gibbs_energy_change {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₁ + p₂ = 1) (β ν₁ ν₂ : ℝ) (hβ : β ≠ 0) :
    Complex.re ((pauliChannel 1 ![0, p₁, p₂, 0] (Matrix.gibbsDensity (twoLevelHam 1 ν₁) β⁻¹) -
      Matrix.gibbsDensity (twoLevelHam 1 ν₁) β⁻¹) * twoLevelHam 1 ν₂).trace =
      2 * ν₂ * Real.tanh (β * ν₁) := by
  rw [gibbsDensity_one_eq_diagonal β ν₁ hβ, pauliFlip_diagonal_energy_change hp₁ hp₂ hsum]
  have hp : 2 * gibbsPop β ν₁ 1 - 1 = Real.tanh (β * ν₁) := by
    linarith [gibbsPop_zero_add_one β ν₁, gibbsPop_one_sub_zero β ν₁]
  rw [hp]

/-- Counterexample refuting the literal sign in Appendix C Eq. (1018): with
`H₂ = ν₂ (|+⟩⟨+| - |-⟩⟨-|)` and `ρ_th = diag(1 - p, p)`, the exact energy change is
`2 ν₂ (2 p - 1) > 0` for `β, ν₁, ν₂ > 0`, whereas literal Eq. (1018) writes
`2 ν₂ (1 - 2 p) < 0`. -/
theorem erratum_eq1018_counterexample :
    ∃ p₁ p₂ β ν₁ ν₂ : ℝ, 0 ≤ p₁ ∧ 0 ≤ p₂ ∧ p₁ + p₂ = 1 ∧ 0 < β ∧ 0 < ν₁ ∧ 0 < ν₂ ∧
      let p := gibbsPop β ν₁ 1
      let ρ := Matrix.diagonal ![(1 - p : ℂ), p]
      Complex.re ((pauliChannel 1 ![0, p₁, p₂, 0] ρ - ρ) * twoLevelHam 1 ν₂).trace ≠
        2 * ν₂ * (1 - 2 * p) := by
  refine ⟨1 / 2, 1 / 2, 1, 1, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp only
  rw [pauliFlip_diagonal_energy_change (by norm_num) (by norm_num) (by norm_num)]
  have h1 := gibbsPop_zero_add_one 1 1
  have h2 := gibbsPop_one_sub_zero 1 1
  rw [mul_one] at h2
  have hp1 : gibbsPop 1 1 1 = (1 + Real.tanh 1) / 2 := by linarith
  have ht : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_pos (by linarith [Real.exp_lt_exp.mpr (show (-1 : ℝ) < 1 by norm_num)])
      (Real.cosh_pos 1)
  intro heq
  rw [hp1] at heq
  linarith

/-- Arbitrary qubit Bloch-sphere matrix `(1 / 2)(I + v_x σ₁ + v_y σ₂ + v_z σ₃)` (Eq. 1023). -/
def blochDensity (vx vy vz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (vx : ℂ) • pauliMat 1 + (vy : ℂ) • pauliMat 2 + (vz : ℂ) • pauliMat 3)

lemma blochDensity_def (vx vy vz : ℝ) :
    blochDensity vx vy vz =
      (1 / 2 : ℂ) • (1 + (vx : ℂ) • pauliMat 1 + (vy : ℂ) • pauliMat 2 + (vz : ℂ) • pauliMat 3) :=
  by rw [blochDensity]

/-- Explicit `2 × 2` matrix form of `blochDensity vx vy vz` matching Eq. (1023). -/
theorem blochDensity_eq_matrix (vx vy vz : ℝ) :
    blochDensity vx vy vz =
      !![((1 + vz) / 2 : ℂ), ((vx : ℂ) - I * vy) / 2;
        ((vx : ℂ) + I * vy) / 2, ((1 - vz) / 2 : ℂ)] := by
  rw [blochDensity_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMat_one, pauliMat_two, pauliMat_three, TauCeti.pauli_apply] <;> ring

lemma isHermitian_blochDensity (vx vy vz : ℝ) : (blochDensity vx vy vz).IsHermitian := by
  rw [blochDensity_eq_matrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

lemma trace_blochDensity (vx vy vz : ℝ) : (blochDensity vx vy vz).trace = 1 := by
  rw [blochDensity_eq_matrix, Matrix.trace, Fin.sum_univ_two]
  simp; ring

lemma det_blochDensity (vx vy vz : ℝ) :
    (blochDensity vx vy vz).det = (((1 - (vx ^ 2 + vy ^ 2 + vz ^ 2)) / 4 : ℝ) : ℂ) := by
  rw [blochDensity_eq_matrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Appendix C Eq. (1023): exact Bloch-sphere eigenvalues `(1 ± √(vx² + vy² + vz²)) / 2`. -/
theorem blochDensity_eigenvalues (vx vy vz : ℝ) :
    let hρ := isHermitian_blochDensity vx vy vz
    let r := Real.sqrt (vx ^ 2 + vy ^ 2 + vz ^ 2)
    hρ.maxEigenvalue = (1 + r) / 2 ∧ hρ.minEigenvalue = (1 - r) / 2 := by
  intro hρ r
  have htr : RCLike.re (blochDensity vx vy vz).trace = 1 := by
    rw [trace_blochDensity, RCLike.re_to_complex, Complex.one_re]
  have hdet : RCLike.re (blochDensity vx vy vz).det = (1 - (vx ^ 2 + vy ^ 2 + vz ^ 2)) / 4 := by
    rw [det_blochDensity, RCLike.re_to_complex, Complex.ofReal_re]
  have hdisc : (RCLike.re (blochDensity vx vy vz).trace) ^ 2 -
      4 * RCLike.re (blochDensity vx vy vz).det = vx ^ 2 + vy ^ 2 + vz ^ 2 := by
    rw [htr, hdet]; ring
  refine ⟨?_, ?_⟩
  · rw [hρ.maxEigenvalue_fin_two, hdisc, htr]
  · rw [hρ.minEigenvalue_fin_two, hdisc, htr]

/-- A Bloch matrix `blochDensity vx vy vz` is a density matrix iff `vx² + vy² + vz² ≤ 1`. -/
theorem isDensityMatrix_blochDensity_iff (vx vy vz : ℝ) :
    (blochDensity vx vy vz).IsDensityMatrix ↔ vx ^ 2 + vy ^ 2 + vz ^ 2 ≤ 1 := by
  have hρ := isHermitian_blochDensity vx vy vz
  have hmin := (blochDensity_eigenvalues vx vy vz).2
  rw [Matrix.isDensityMatrix_iff, hρ.posSemidef_iff_minEigenvalue_nonneg, hmin]
  have htr : (blochDensity vx vy vz).trace = 1 := trace_blochDensity vx vy vz
  have hle_iff : 0 ≤ (1 - Real.sqrt (vx ^ 2 + vy ^ 2 + vz ^ 2)) / 2 ↔
      vx ^ 2 + vy ^ 2 + vz ^ 2 ≤ 1 := by
    rw [div_nonneg_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · have hs : Real.sqrt (vx ^ 2 + vy ^ 2 + vz ^ 2) ≤ 1 := by linarith
        have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hs
        rwa [Real.mul_self_sqrt (by positivity), one_mul] at hsq
      · linarith
    · intro hball
      left
      exact ⟨by linarith [Real.sqrt_le_one.mpr hball], by norm_num⟩
  simp [htr, hle_iff]

/-- Appendix C Eq. (1030): action of `pauliChannel 1 ![0, p₁, p₂, 0]` on `blochDensity`. -/
theorem pauliFlip_blochDensity_eq {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₁ + p₂ = 1) (vx vy vz : ℝ) :
    pauliChannel 1 ![0, p₁, p₂, 0] (blochDensity vx vy vz) =
      blochDensity ((p₁ - p₂) * vx) (-(p₁ - p₂) * vy) (-vz) := by
  have hp : ∀ i : Fin 4, 0 ≤ ![0, p₁, p₂, 0] i := by
    intro i; fin_cases i <;> simp [hp₁, hp₂]
  rw [pauliChannel_apply 1 hp, blochDensity_eq_matrix, blochDensity_eq_matrix]
  have h1 : ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
  simp only [Fin.sum_univ_four, rotatedPauli_def, h1, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Complex.ofReal_zero, zero_smul,
    zero_add, add_zero]
  have hp2 : (p₂ : ℂ) = 1 - p₁ := eq_sub_of_add_eq' (by exact_mod_cast hsum)
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [pauliMat_one, pauliMat_two, TauCeti.pauli_apply, Matrix.conjTranspose_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, hp2];
     ring_nf; (try rw [hI3]); rw [hI2]; ring)

private lemma finTwo_card_symm_zero :
    (finCongr (Fintype.card_fin 2)).symm 0 = ⟨0, Fintype.card_pos⟩ := Fin.ext rfl

private lemma finTwo_card_symm_one :
    (finCongr (Fintype.card_fin 2)).symm 1 =
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  Fin.ext (by change (1 : ℕ) = Fintype.card (Fin 2) - 1; rw [Fintype.card_fin])

/-- Exact von Neumann entropy of `blochDensity vx vy vz` in terms of `r = √(vx² + vy² + vz²)` for
any Bloch vector `vx² + vy² + vz² ≤ 1`. -/
theorem blochDensity_vonNeumannEntropy (vx vy vz : ℝ) (hball : vx ^ 2 + vy ^ 2 + vz ^ 2 ≤ 1) :
    (blochDensity vx vy vz).vonNeumannEntropy =
      Real.negMulLog ((1 + Real.sqrt (vx ^ 2 + vy ^ 2 + vz ^ 2)) / 2) +
        Real.negMulLog ((1 - Real.sqrt (vx ^ 2 + vy ^ 2 + vz ^ 2)) / 2) := by
  have hdm := (isDensityMatrix_blochDensity_iff vx vy vz).mpr hball
  have hρ := hdm.isHermitian
  have ⟨hmax, hmin⟩ := blochDensity_eigenvalues vx vy vz
  rw [hρ.vonNeumannEntropy_eq_sum_negMulLog,
    ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))))]
  simp only [hρ.eigenvalues_apply_equivOfCardEq]
  rw [← Equiv.sum_comp (finCongr (Fintype.card_fin 2)).symm, Fin.sum_univ_two,
    finTwo_card_symm_zero, finTwo_card_symm_one, ← Matrix.IsHermitian.maxEigenvalue_def,
    ← Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last, hmax, hmin]

/-- Appendix C: swapping diagonal populations conserves `Matrix.vonNeumannEntropy` for any
probability `0 ≤ p ≤ 1`. -/
theorem pauliFlip_diagonal_vonNeumannEntropy {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₁ + p₂ = 1) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (pauliChannel 1 ![0, p₁, p₂, 0] (Matrix.diagonal ![(1 - p : ℂ), p])).vonNeumannEntropy =
      (Matrix.diagonal ![(1 - p : ℂ), p]).vonNeumannEntropy := by
  have hdiag : Matrix.diagonal ![(1 - p : ℂ), p] = blochDensity 0 0 (1 - 2 * p) := by
    rw [blochDensity_eq_matrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  have hball : (0 : ℝ) ^ 2 + 0 ^ 2 + (1 - 2 * p) ^ 2 ≤ 1 := by
    have hmul : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
    linarith
  have hr : ((p₁ - p₂) * 0) ^ 2 + (-(p₁ - p₂) * 0) ^ 2 + (-(1 - 2 * p)) ^ 2 =
      (0 : ℝ) ^ 2 + 0 ^ 2 + (1 - 2 * p) ^ 2 := by ring
  have hball' : ((p₁ - p₂) * 0) ^ 2 + (-(p₁ - p₂) * 0) ^ 2 + (-(1 - 2 * p)) ^ 2 ≤ 1 := by
    rw [hr]; exact hball
  rw [hdiag, pauliFlip_blochDensity_eq hp₁ hp₂ hsum,
    blochDensity_vonNeumannEntropy _ _ _ hball',
    blochDensity_vonNeumannEntropy _ _ _ hball, hr]

private lemma strictAntiOn_binaryHalfEntropy :
    StrictAntiOn
      (fun r : ℝ ↦ Real.negMulLog ((1 + r) / 2) + Real.negMulLog ((1 - r) / 2))
      (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ ?_
  · exact ((Real.continuous_negMulLog.comp (by fun_prop)).add
      (Real.continuous_negMulLog.comp (by fun_prop))).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have hp : (1 + x) / 2 ≠ 0 := by linarith [hx.1]
    have hm : (1 - x) / 2 ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).const_add 1).div_const 2
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) / 2) (-1 / 2) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).div_const 2
    have hcomp1 : HasDerivAt (fun t : ℝ ↦ Real.negMulLog ((1 + t) / 2))
        ((-Real.log ((1 + x) / 2) - 1) * (1 / 2)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_negMulLog hp).comp x hd1
    have hcomp2 : HasDerivAt (fun t : ℝ ↦ Real.negMulLog ((1 - t) / 2))
        ((-Real.log ((1 - x) / 2) - 1) * (-1 / 2)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_negMulLog hm).comp x hd2
    have hderiv : deriv (fun r : ℝ ↦ Real.negMulLog ((1 + r) / 2) +
        Real.negMulLog ((1 - r) / 2)) x =
        (-Real.log ((1 + x) / 2) - 1) * (1 / 2) +
          (-Real.log ((1 - x) / 2) - 1) * (-1 / 2) := by
      simpa only [Pi.add_def] using (hcomp1.add hcomp2).deriv
    rw [hderiv]
    have hlt : (1 - x) / 2 < (1 + x) / 2 := by linarith [hx.1]
    have hpos : 0 < (1 - x) / 2 := by linarith [hx.2]
    have hlog : Real.log ((1 - x) / 2) < Real.log ((1 + x) / 2) := Real.log_lt_log hpos hlt
    linarith

/-- When `p₁ = 1, p₂ = 0`, `pauliChannel 1 ![0, p₁, p₂, 0]` reduces to unitary conjugation
by `σ₁`. -/
theorem pauliFlip_eq_unitaryChannel_one {p₁ p₂ : ℝ} (hp₁ : p₁ = 1) (hp₂ : p₂ = 0) :
    pauliChannel 1 ![0, p₁, p₂, 0] = Matrix.unitaryChannel (pauliMat 1) := by
  subst hp₁ hp₂
  ext X i j
  have hp : ∀ k : Fin 4, (0 : ℝ) ≤ ![0, 1, 0, 0] k := by intro k; fin_cases k <;> simp
  rw [pauliChannel_apply 1 hp, Matrix.unitaryChannel_apply]
  simp [Fin.sum_univ_four, rotatedPauli_def]

/-- When `p₁ = 0, p₂ = 1`, `pauliChannel 1 ![0, p₁, p₂, 0]` reduces to unitary conjugation
by `σ₂`. -/
theorem pauliFlip_eq_unitaryChannel_two {p₁ p₂ : ℝ} (hp₁ : p₁ = 0) (hp₂ : p₂ = 1) :
    pauliChannel 1 ![0, p₁, p₂, 0] = Matrix.unitaryChannel (pauliMat 2) := by
  subst hp₁ hp₂
  ext X i j
  have hp : ∀ k : Fin 4, (0 : ℝ) ≤ ![0, 0, 1, 0] k := by intro k; fin_cases k <;> simp
  rw [pauliChannel_apply 1 hp, Matrix.unitaryChannel_apply]
  simp [Fin.sum_univ_four, rotatedPauli_def]

/-- Appendix C lines 1035–1036: for any coherent qubit state (`0 < vx² + vy²`) inside the Bloch
ball, `pauliChannel 1 ![0, p₁, p₂, 0]` strictly increases von Neumann entropy whenever both
`p₁ > 0` and `p₂ > 0`. -/
theorem pauliFlip_blochDensity_vonNeumannEntropy_gt {p₁ p₂ vx vy vz : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hsum : p₁ + p₂ = 1)
    (hball : vx ^ 2 + vy ^ 2 + vz ^ 2 ≤ 1) (hcoh : 0 < vx ^ 2 + vy ^ 2) :
    (blochDensity vx vy vz).vonNeumannEntropy <
      (pauliChannel 1 ![0, p₁, p₂, 0] (blochDensity vx vy vz)).vonNeumannEntropy := by
  let r₁ : ℝ := Real.sqrt (vx ^ 2 + vy ^ 2 + vz ^ 2)
  let r₂ : ℝ := Real.sqrt (((p₁ - p₂) * vx) ^ 2 + (-(p₁ - p₂) * vy) ^ 2 + (-vz) ^ 2)
  have hsq_lt : (p₁ - p₂) ^ 2 < 1 := by
    have h4 : 1 - (p₁ - p₂) ^ 2 = 4 * p₁ * p₂ := by
      calc 1 - (p₁ - p₂) ^ 2 = (p₁ + p₂) ^ 2 - (p₁ - p₂) ^ 2 := by rw [hsum, one_pow]
        _ = 4 * p₁ * p₂ := by ring
    nlinarith [mul_pos hp₁ hp₂]
  have hr_sq : ((p₁ - p₂) * vx) ^ 2 + (-(p₁ - p₂) * vy) ^ 2 + (-vz) ^ 2 <
      vx ^ 2 + vy ^ 2 + vz ^ 2 := by
    have hid : ((p₁ - p₂) * vx) ^ 2 + (-(p₁ - p₂) * vy) ^ 2 + (-vz) ^ 2 =
        (p₁ - p₂) ^ 2 * (vx ^ 2 + vy ^ 2) + vz ^ 2 := by ring
    rw [hid]
    nlinarith
  have hr2_lt : r₂ < r₁ := Real.sqrt_lt_sqrt (by positivity) hr_sq
  have hr1_mem : r₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hball⟩
  have hr2_mem : r₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (hr_sq.le.trans hball)⟩
  rw [pauliFlip_blochDensity_eq hp₁.le hp₂.le hsum,
    blochDensity_vonNeumannEntropy _ _ _ hball,
    blochDensity_vonNeumannEntropy _ _ _ (hr_sq.le.trans hball)]
  exact strictAntiOn_binaryHalfEntropy hr2_mem hr1_mem hr2_lt

/-- Appendix C lines 1035–1036: for any coherent qubit state (`0 < vx² + vy²`) inside the Bloch
ball, `pauliChannel 1 ![0, p₁, p₂, 0]` conserves `Matrix.vonNeumannEntropy` iff
`p₁ = 0 ∨ p₂ = 0`. -/
theorem pauliFlip_blochDensity_vonNeumannEntropy_eq_iff {p₁ p₂ vx vy vz : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hsum : p₁ + p₂ = 1)
    (hball : vx ^ 2 + vy ^ 2 + vz ^ 2 ≤ 1) (hcoh : 0 < vx ^ 2 + vy ^ 2) :
    (pauliChannel 1 ![0, p₁, p₂, 0] (blochDensity vx vy vz)).vonNeumannEntropy =
      (blochDensity vx vy vz).vonNeumannEntropy ↔ p₁ = 0 ∨ p₂ = 0 := by
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    have hlt := pauliFlip_blochDensity_vonNeumannEntropy_gt
      (lt_of_le_of_ne hp₁ hnot.1.symm) (lt_of_le_of_ne hp₂ hnot.2.symm) hsum hball hcoh
    linarith
  · rintro (rfl | rfl)
    · have hp : p₂ = 1 := by linarith
      subst hp
      rw [pauliFlip_eq_unitaryChannel_two rfl rfl, Matrix.unitaryChannel_apply]
      have hW : (pauliMat 2)ᴴ * pauliMat 2 = 1 := by
        rw [(isHermitian_pauliMat 2).eq, pauliMat_mul_self]
      exact Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW _
    · have hp : p₁ = 1 := by linarith
      subst hp
      rw [pauliFlip_eq_unitaryChannel_one rfl rfl, Matrix.unitaryChannel_apply]
      have hW : (pauliMat 1)ᴴ * pauliMat 1 = 1 := by
        rw [(isHermitian_pauliMat 1).eq, pauliMat_mul_self]
      exact Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW _

/-! ### Appendix D: Monitored vs. unmonitored Landau–Zener model and Eq. (1076) erratum -/

/-- Literal Landau–Zener expansion unitary `U` from Appendix D Eq. (1040) in `{|+⟩, |-⟩}`. -/
def lzUnitaryUMat (δ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt (1 - δ) : ℂ) * Complex.exp (-I * φ), -(Real.sqrt δ : ℂ);
    (Real.sqrt δ : ℂ), (Real.sqrt (1 - δ) : ℂ) * Complex.exp (I * φ)]

lemma lzUnitaryUMat_def (δ φ : ℝ) :
    lzUnitaryUMat δ φ =
      !![(Real.sqrt (1 - δ) : ℂ) * Complex.exp (-I * φ), -(Real.sqrt δ : ℂ);
        (Real.sqrt δ : ℂ), (Real.sqrt (1 - δ) : ℂ) * Complex.exp (I * φ)] := by
  rw [lzUnitaryUMat]

private lemma conj_exp_I_mul (θ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (I * θ)) = Complex.exp (-(I * θ)) := by
  rw [← Complex.exp_conj]; simp

private lemma conj_exp_neg_I_mul (θ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (-(I * θ))) = Complex.exp (I * θ) := by
  rw [← Complex.exp_conj]; simp

private lemma exp_I_mul_neg (θ : ℝ) :
    Complex.exp (I * θ) * Complex.exp (-(I * θ)) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma exp_neg_mul_I (θ : ℝ) :
    Complex.exp (-(I * θ)) * Complex.exp (I * θ) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- Literal `lzUnitaryUMat δ φ` is unitary for `0 ≤ δ ≤ 1`. -/
theorem lzUnitaryUMat_mem_unitaryGroup {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    lzUnitaryUMat δ φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, lzUnitaryUMat_def, star_eq_conjTranspose]
  have hsq1 : (Real.sqrt (1 - δ) : ℂ) ^ 2 = 1 - (δ : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by linarith)
  have hsq2 : (Real.sqrt δ : ℂ) ^ 2 = (δ : ℂ) := by exact_mod_cast Real.sq_sqrt hδ0
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      conj_exp_I_mul, conj_exp_neg_I_mul]
  · linear_combination (Complex.exp (-(I * φ)) * Complex.exp (I * φ)) * hsq1 +
      (1 - (δ : ℂ)) * exp_neg_mul_I φ + hsq2
  · ring
  · ring
  · linear_combination hsq2 +
      (Complex.exp (I * φ) * Complex.exp (-(I * φ))) * hsq1 +
      (1 - (δ : ℂ)) * exp_I_mul_neg φ

/-- Literal Landau–Zener expansion unitary `U ∈ U(2)` (Eq. 1040). -/
def lzUnitaryU {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨lzUnitaryUMat δ φ, lzUnitaryUMat_mem_unitaryGroup hδ0 hδ1 φ⟩

lemma lzUnitaryU_def {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    (lzUnitaryU hδ0 hδ1 φ).1 = lzUnitaryUMat δ φ := by
  rw [lzUnitaryU]

/-- Literal Landau–Zener compression unitary `V = C U† C = Uᵀ` (Eq. 1044). -/
def lzUnitaryVMat (δ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (lzUnitaryUMat δ φ)ᵀ

lemma lzUnitaryVMat_def (δ φ : ℝ) : lzUnitaryVMat δ φ = (lzUnitaryUMat δ φ)ᵀ := by
  rw [lzUnitaryVMat]

lemma lzUnitaryVMat_eq_conj (δ φ : ℝ) :
    lzUnitaryVMat δ φ = Matrix.map (lzUnitaryUMat δ φ)ᴴ star := by
  rw [lzUnitaryVMat_def]
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

theorem lzUnitaryVMat_mem_unitaryGroup {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    lzUnitaryVMat δ φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp (lzUnitaryUMat_mem_unitaryGroup hδ0 hδ1 φ)
  have htr : (lzUnitaryUMat δ φ)ᵀ * (lzUnitaryUMat δ φ)ᵀᴴ =
      (star (lzUnitaryUMat δ φ) * lzUnitaryUMat δ φ)ᵀ := by
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, star_eq_conjTranspose, mul_comm]
  rw [Matrix.mem_unitaryGroup_iff, lzUnitaryVMat_def, star_eq_conjTranspose, htr, hU,
    Matrix.transpose_one]

/-- Literal Landau–Zener compression unitary `V ∈ U(2)` (Eq. 1044). -/
def lzUnitaryV {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨lzUnitaryVMat δ φ, lzUnitaryVMat_mem_unitaryGroup hδ0 hδ1 φ⟩

lemma lzUnitaryV_def {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    (lzUnitaryV hδ0 hδ1 φ).1 = lzUnitaryVMat δ φ := by
  rw [lzUnitaryV]

/-- `deltaOf 1 1 (lzUnitaryU hδ0 hδ1 φ) = δ`. -/
theorem deltaOf_lzUnitaryU {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    deltaOf 1 1 (lzUnitaryU hδ0 hδ1 φ) = δ := by
  rw [deltaOf_def, transProbU_def, lzUnitaryU_def, lzUnitaryUMat_def]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hδ0]

/-- `zetaOf 1 1 (lzUnitaryV hδ0 hδ1 φ) = δ`. -/
theorem zetaOf_lzUnitaryV {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    zetaOf 1 1 (lzUnitaryV hδ0 hδ1 φ) = δ := by
  rw [zetaOf_def, transProbV_def, lzUnitaryV_def, lzUnitaryVMat_def, lzUnitaryUMat_def]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hδ0]

/-- First measurement ket `|π₁⟩ = e^{-iχ} sin(α/2) |+⟩ - cos(α/2) |-⟩` (Eq. 1048). -/
def lzKet1 (α χ : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp (-I * χ) * Real.sin (α / 2), -(Real.cos (α / 2) : ℂ)]

/-- Second measurement ket `|π₂⟩ = cos(α/2) |+⟩ + e^{iχ} sin(α/2) |-⟩` (Eq. 1052). -/
def lzKet2 (α χ : ℝ) : Fin 2 → ℂ :=
  ![(Real.cos (α / 2) : ℂ), Complex.exp (I * χ) * Real.sin (α / 2)]

lemma lzKet1_def (α χ : ℝ) :
    lzKet1 α χ = ![Complex.exp (-I * χ) * Real.sin (α / 2), -(Real.cos (α / 2) : ℂ)] := by
  rw [lzKet1]

lemma lzKet2_def (α χ : ℝ) :
    lzKet2 α χ = ![(Real.cos (α / 2) : ℂ), Complex.exp (I * χ) * Real.sin (α / 2)] := by
  rw [lzKet2]

/-- First projector `π₁ = |π₁⟩⟨π₁|` of the Shanhe et al. measurement channel. -/
def lzPi1 (α χ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ketProj (lzKet1 α χ)

/-- Second projector `π₂ = |π₂⟩⟨π₂|` of the Shanhe et al. measurement channel. -/
def lzPi2 (α χ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ketProj (lzKet2 α χ)

lemma lzPi1_def (α χ : ℝ) : lzPi1 α χ = ketProj (lzKet1 α χ) := by rw [lzPi1]
lemma lzPi2_def (α χ : ℝ) : lzPi2 α χ = ketProj (lzKet2 α χ) := by rw [lzPi2]

/-- The projective unital channel `projChannel (lzKet1 α χ) (lzKet2 α χ)` (Eqs. 1048–1052). -/
def lzChannel (α χ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  projChannel (lzKet1 α χ) (lzKet2 α χ)

lemma lzChannel_def (α χ : ℝ) :
    lzChannel α χ = projChannel (lzKet1 α χ) (lzKet2 α χ) := by
  rw [lzChannel]

lemma lzKet_orthonormal (α χ : ℝ) :
    dotProduct (star (lzKet1 α χ)) (lzKet1 α χ) = 1 ∧
      dotProduct (star (lzKet2 α χ)) (lzKet2 α χ) = 1 ∧
      dotProduct (star (lzKet1 α χ)) (lzKet2 α χ) = 0 := by
  rw [lzKet1_def, lzKet2_def]
  have hcs : (Real.sin (α / 2) : ℂ) ^ 2 + (Real.cos (α / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (α / 2)
  refine ⟨?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_two, conj_exp_neg_I_mul, -Complex.ofReal_cos,
      -Complex.ofReal_sin]
    linear_combination (Real.sin (α / 2) : ℂ) ^ 2 * exp_I_mul_neg χ + hcs
  · simp [dotProduct, Fin.sum_univ_two, conj_exp_I_mul, -Complex.ofReal_cos,
      -Complex.ofReal_sin]
    linear_combination (Real.sin (α / 2) : ℂ) ^ 2 * exp_neg_mul_I χ + hcs
  · simp [dotProduct, Fin.sum_univ_two, conj_exp_neg_I_mul, -Complex.ofReal_cos,
      -Complex.ofReal_sin]
    ring

theorem lzPi1_add_lzPi2 (α χ : ℝ) : lzPi1 α χ + lzPi2 α χ = 1 := by
  have ⟨h1, h2, h12⟩ := lzKet_orthonormal α χ
  rw [lzPi1_def, lzPi2_def]
  exact ketProj_add_eq_one_of_orthonormal h1 h2 h12

theorem isQuantumChannel_lzChannel (α χ : ℝ) : Matrix.IsQuantumChannel (lzChannel α χ) := by
  rw [lzChannel_def]
  have hsum : ketProj (lzKet1 α χ) + ketProj (lzKet2 α χ) = 1 := by
    rw [← lzPi1_def, ← lzPi2_def]; exact lzPi1_add_lzPi2 α χ
  exact isQuantumChannel_projChannel hsum

theorem lzChannel_one (α χ : ℝ) : lzChannel α χ 1 = 1 := by
  rw [lzChannel_def]
  have hsum : ketProj (lzKet1 α χ) + ketProj (lzKet2 α χ) = 1 := by
    rw [← lzPi1_def, ← lzPi2_def]; exact lzPi1_add_lzPi2 α χ
  exact projChannel_one hsum

/-- Appendix D Eq. (1056): `θ = sin² α / 2` for `lzChannel α χ`. -/
theorem thetaOf_lzChannel (α χ : ℝ) : thetaOf 1 (lzChannel α χ) = Real.sin α ^ 2 / 2 := by
  rw [lzChannel_def, thetaOf_projChannel_eq_inner]
  have h1 : ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
  simp only [h1, Matrix.conjTranspose_one, Matrix.one_mulVec, lzKet1_def, lzKet2_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, Complex.norm_real, norm_mul]
  have hnorm1 : ‖Complex.exp (-I * χ)‖ = 1 := by
    rw [show -I * (χ : ℂ) = ((-χ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hnorm2 : ‖Complex.exp (I * χ)‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm1, hnorm2, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hsin : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    rw [← Real.sin_two_mul (α / 2), mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [hsin]
  ring

/-- Appendix D Eqs. (1061), (1064), (1069): monitored Landau–Zener averages. -/
theorem lz_monitored_averages {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ α χ β ν₁ ν₂ : ℝ) :
    avgQM β ν₁ ν₂ (deltaOf 1 1 (lzUnitaryU hδ0 hδ1 φ)) (thetaOf 1 (lzChannel α χ)) =
        (1 - 2 * δ) * Real.sin α ^ 2 * ν₂ * Real.tanh (β * ν₁) ∧
      avgQT β ν₁ (deltaOf 1 1 (lzUnitaryU hδ0 hδ1 φ)) (zetaOf 1 1 (lzUnitaryV hδ0 hδ1 φ))
          (thetaOf 1 (lzChannel α χ)) =
        -2 * (Real.sin α ^ 2 / 2 + 2 * δ * (1 - Real.sin α ^ 2) * (1 - δ)) *
          ν₁ * Real.tanh (β * ν₁) ∧
      avgW β ν₁ ν₂ (deltaOf 1 1 (lzUnitaryU hδ0 hδ1 φ)) (zetaOf 1 1 (lzUnitaryV hδ0 hδ1 φ))
          (thetaOf 1 (lzChannel α χ)) =
        2 * ((1 - 2 * δ) * Real.sin α ^ 2 * ν₂ / 2 -
          (Real.sin α ^ 2 / 2 + (1 - Real.sin α ^ 2) * 2 * δ * (1 - δ)) * ν₁) *
          Real.tanh (β * ν₁) := by
  rw [avgQM_def, avgQT_def, avgW_def, deltaOf_lzUnitaryU, zetaOf_lzUnitaryV, thetaOf_lzChannel]
  refine ⟨by ring, by ring, by ring⟩

private lemma lzPi_diff_eq (α χ : ℝ) :
    lzPi2 α χ - lzPi1 α χ =
      !![(Real.cos α : ℂ), Complex.exp (-I * χ) * Real.sin α;
        Complex.exp (I * χ) * Real.sin α, -(Real.cos α : ℂ)] := by
  rw [lzPi2_def, lzPi1_def, lzKet2_def, lzKet1_def]
  have hcosR : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    rw [← Real.cos_two_mul', mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  have hsinR : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  have hcos : (Real.cos α : ℂ) =
      (Real.cos (α / 2) : ℂ) ^ 2 - (Real.sin (α / 2) : ℂ) ^ 2 := by exact_mod_cast hcosR
  have hsin : (Real.sin α : ℂ) = 2 * (Real.sin (α / 2) : ℂ) * (Real.cos (α / 2) : ℂ) := by
    exact_mod_cast hsinR
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, conj_exp_I_mul, conj_exp_neg_I_mul]
  · linear_combination -hcos - (Real.sin (α / 2) : ℂ) ^ 2 * exp_neg_mul_I χ
  · linear_combination -Complex.exp (-(I * χ)) * hsin
  · linear_combination -Complex.exp (I * χ) * hsin
  · linear_combination hcos + (Real.sin (α / 2) : ℂ) ^ 2 * exp_I_mul_neg χ

private lemma lzChannel_traceless (α χ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.trace = 0) :
    lzChannel α χ M =
      ((M * (lzPi2 α χ - lzPi1 α χ)).trace / 2) • (lzPi2 α χ - lzPi1 α χ) := by
  set P := lzPi2 α χ - lzPi1 α χ
  have hP : P = !![(Real.cos α : ℂ), Complex.exp (-I * χ) * Real.sin α;
      Complex.exp (I * χ) * Real.sin α, -(Real.cos α : ℂ)] := lzPi_diff_eq α χ
  have hsum : lzPi1 α χ + lzPi2 α χ = 1 := lzPi1_add_lzPi2 α χ
  have h1 : lzPi1 α χ = (1 / 2 : ℂ) • (1 - P) := by
    ext i j
    have hij := congrFun₂ hsum i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, P] at hij ⊢
    linear_combination (1 / 2 : ℂ) * hij
  have h2 : lzPi2 α χ = (1 / 2 : ℂ) • (1 + P) := by
    ext i j
    have hij := congrFun₂ hsum i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, P] at hij ⊢
    linear_combination (1 / 2 : ℂ) * hij
  rw [lzChannel_def, projChannel_apply, ← lzPi1_def, ← lzPi2_def, h1, h2]
  have hcomb : ((1 / 2 : ℂ) • (1 - P)) * M * ((1 / 2 : ℂ) • (1 - P)) +
      ((1 / 2 : ℂ) • (1 + P)) * M * ((1 / 2 : ℂ) • (1 + P)) =
      (1 / 2 : ℂ) • (M + P * M * P) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    ext i j; simp; ring
  rw [hcomb]
  have hM11 : M 1 1 = -M 0 0 := by
    have ht : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hM
    exact eq_neg_of_add_eq_zero_right ht
  have hexp : Complex.exp (I * χ) * Complex.exp (-(I * χ)) = 1 := exp_I_mul_neg χ
  have hcs : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq α
  rw [hP]
  ext i j
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, neg_mul, hM11]
  · linear_combination -(M 0 0 / 2) * hcs - (M 0 0 * (Real.sin α : ℂ) ^ 2 / 2) * hexp
  · linear_combination -(M 0 1 / 2) * hcs - (M 0 1 * (Real.sin α : ℂ) ^ 2 / 2) * hexp
  · linear_combination -(M 1 0 / 2) * hcs - (M 1 0 * (Real.sin α : ℂ) ^ 2 / 2) * hexp
  · linear_combination (M 0 0 / 2) * hcs + (M 0 0 * (Real.sin α : ℂ) ^ 2 / 2) * hexp

private lemma gibbsDensity_one_eq_bloch (β ν₁ : ℝ) (hβ : β ≠ 0) :
    Matrix.gibbsDensity (twoLevelHam 1 ν₁) β⁻¹ =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((-Real.tanh (β * ν₁) / 2 : ℝ) : ℂ) • pauliMat 3 := by
  rw [gibbsDensity_twoLevelHam 1 β ν₁ hβ]
  have h1 : ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
  rw [h1, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  have hp : gibbsPop β ν₁ 0 + gibbsPop β ν₁ 1 = 1 := gibbsPop_zero_add_one β ν₁
  have ht : gibbsPop β ν₁ 1 - gibbsPop β ν₁ 0 = Real.tanh (β * ν₁) :=
    gibbsPop_one_sub_zero β ν₁
  set t : ℝ := Real.tanh (β * ν₁)
  ext i j; fin_cases i <;> fin_cases j
  · suffices (gibbsPop β ν₁ 0 : ℂ) = 1 / 2 + ((-t / 2 : ℝ) : ℂ) by
      simpa [pauliMat_three, TauCeti.pauli_apply, -gibbsPop_zero] using this
    rw [show gibbsPop β ν₁ 0 = 1 / 2 + -t / 2 by linarith]; push_cast; ring
  · simp [pauliMat_three, TauCeti.pauli_apply]
  · simp [pauliMat_three, TauCeti.pauli_apply]
  · suffices (gibbsPop β ν₁ 1 : ℂ) = 1 / 2 + -((-t / 2 : ℝ) : ℂ) by
      simpa [pauliMat_three, TauCeti.pauli_apply, -gibbsPop_one] using this
    rw [show gibbsPop β ν₁ 1 = 1 / 2 + -(-t / 2) by linarith]; push_cast; ring

private lemma twoLevelHam_one_eq_pauli (ν : ℝ) :
    twoLevelHam 1 ν = (ν : ℂ) • pauliMat 3 := by
  rw [twoLevelHam_eq_rotatedPauli, rotatedPauli_def]
  have h1 : ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
  rw [h1, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

private lemma unitary_pauli3_conj {s₁ s₂ : ℝ} (hs2 : s₂ ^ 2 = 1) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    let U : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(Real.sqrt (1 - δ) : ℂ) * Complex.exp (s₁ * I * φ), s₂ * (Real.sqrt δ : ℂ);
        -s₂ * (Real.sqrt δ : ℂ), (Real.sqrt (1 - δ) : ℂ) * Complex.exp (-s₁ * I * φ)]
    U * pauliMat 3 * Uᴴ =
      !![((1 - 2 * δ : ℝ) : ℂ),
        ((-2 * s₂ * Real.sqrt (δ * (1 - δ)) : ℝ) : ℂ) * Complex.exp (s₁ * I * φ);
        ((-2 * s₂ * Real.sqrt (δ * (1 - δ)) : ℝ) : ℂ) * Complex.exp (-s₁ * I * φ),
        -((1 - 2 * δ : ℝ) : ℂ)] := by
  intro U
  have hsq1 : (Real.sqrt (1 - δ) : ℂ) ^ 2 = 1 - (δ : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by linarith)
  have hsq2 : (Real.sqrt δ : ℂ) ^ 2 = (δ : ℂ) := by exact_mod_cast Real.sq_sqrt hδ0
  have hsqrt : (Real.sqrt (1 - δ) : ℂ) * Real.sqrt δ = (Real.sqrt (δ * (1 - δ)) : ℂ) := by
    exact_mod_cast (by rw [mul_comm, Real.sqrt_mul hδ0] :
      Real.sqrt (1 - δ) * Real.sqrt δ = Real.sqrt (δ * (1 - δ)))
  have hs2c : (s₂ : ℂ) ^ 2 = 1 := by exact_mod_cast hs2
  have hexp : Complex.exp (s₁ * I * φ) * Complex.exp (-(s₁ * I * φ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U, pauliMat_three, TauCeti.pauli_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, ← Complex.exp_conj]
  · linear_combination (Real.sqrt (1 - δ) : ℂ) ^ 2 * hexp + hsq1 - (s₂ : ℂ) ^ 2 * hsq2 -
      (δ : ℂ) * hs2c
  · linear_combination (-2 * (s₂ : ℂ) * Complex.exp (s₁ * I * φ)) * hsqrt
  · linear_combination (-2 * (s₂ : ℂ) * Complex.exp (-(s₁ * I * φ))) * hsqrt
  · linear_combination (s₂ : ℂ) ^ 2 * hsq2 + (δ : ℂ) * hs2c -
      (Real.sqrt (1 - δ) : ℂ) ^ 2 * hexp - hsq1

private lemma trace_lzConj_mul_lzPiDiff (s₁ s₂ δ φ α χ : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      !![((1 - 2 * δ : ℝ) : ℂ),
        ((-2 * s₂ * Real.sqrt (δ * (1 - δ)) : ℝ) : ℂ) * Complex.exp (s₁ * I * φ);
        ((-2 * s₂ * Real.sqrt (δ * (1 - δ)) : ℝ) : ℂ) * Complex.exp (-s₁ * I * φ),
        -((1 - 2 * δ : ℝ) : ℂ)]
    (M * (lzPi2 α χ - lzPi1 α χ)).trace / 2 =
      (((1 - 2 * δ) * Real.cos α -
        2 * s₂ * Real.sqrt (δ * (1 - δ)) * Real.sin α * Real.cos (s₁ * φ + χ) : ℝ) : ℂ) := by
  intro M
  rw [lzPi_diff_eq]
  have hcos : Complex.exp (s₁ * I * φ + I * χ) + Complex.exp (-(s₁ * I * φ + I * χ)) =
      2 * (Real.cos (s₁ * φ + χ) : ℂ) := by
    have h1 : s₁ * I * φ + I * χ = ((s₁ * φ + χ : ℝ) : ℂ) * I := by push_cast; ring
    have h2 : -(↑(s₁ * φ + χ) * I) = (((-(s₁ * φ + χ) : ℝ) : ℂ)) * I := by push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
      Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  have hsum : Complex.exp (s₁ * I * φ) * Complex.exp (I * χ) +
      Complex.exp (-(s₁ * I * φ)) * Complex.exp (-(I * χ)) =
      2 * (Real.cos (s₁ * φ + χ) : ℂ) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← neg_add, hcos]
  simp only [M, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two]
  have hid : (((((1 - 2 * δ : ℝ) : ℂ) * Real.cos α +
        ((-2 * s₂ * Real.sqrt (δ * (1 - δ)) : ℝ) : ℂ) * Complex.exp (s₁ * I * φ) *
          (Complex.exp (I * χ) * Real.sin α)) +
        (((-2 * s₂ * Real.sqrt (δ * (1 - δ)) : ℝ) : ℂ) * Complex.exp (-s₁ * I * φ) *
          (Complex.exp (-I * χ) * Real.sin α) +
          -((1 - 2 * δ : ℝ) : ℂ) * -Real.cos α)) / 2) =
      ((1 - 2 * δ : ℝ) : ℂ) * Real.cos α -
        (s₂ : ℂ) * Real.sqrt (δ * (1 - δ)) * Real.sin α *
          (Complex.exp (s₁ * I * φ) * Complex.exp (I * χ) +
            Complex.exp (-(s₁ * I * φ)) * Complex.exp (-(I * χ))) := by
    push_cast; simp only [neg_mul]; ring
  rw [hid, hsum]; push_cast; ring

private lemma lzChannel_one_eq_one (α χ : ℝ) : lzChannel α χ 1 = 1 := lzChannel_one α χ

private lemma unmonitoredQM_of_conj (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U * Uᴴ = 1)
    {s₁ s₂ δ : ℝ} (φ α χ β ν₁ ν₂ : ℝ) (hβ : β ≠ 0)
    (hconj : U * pauliMat 3 * Uᴴ =
      !![((1 - 2 * δ : ℝ) : ℂ),
        ((-2 * s₂ * Real.sqrt (δ * (1 - δ)) : ℝ) : ℂ) * Complex.exp (s₁ * I * φ);
        ((-2 * s₂ * Real.sqrt (δ * (1 - δ)) : ℝ) : ℂ) * Complex.exp (-s₁ * I * φ),
        -((1 - 2 * δ : ℝ) : ℂ)]) :
    let ρ₁ := Matrix.gibbsDensity (twoLevelHam 1 ν₁) β⁻¹
    let ρ₂ := U * ρ₁ * Uᴴ
    Complex.re ((lzChannel α χ ρ₂ - ρ₂) * twoLevelHam 1 ν₂).trace =
      ν₂ * Real.sin α *
        (2 * s₂ * Real.sqrt (δ * (1 - δ)) * Real.cos α * Real.cos (s₁ * φ + χ) +
          Real.sin α - 2 * δ * Real.sin α) * Real.tanh (β * ν₁) := by
  intro ρ₁ ρ₂
  set t : ℝ := Real.tanh (β * ν₁)
  set P := lzPi2 α χ - lzPi1 α χ
  set M := U * pauliMat 3 * Uᴴ
  have hM_tr : M.trace = 0 := by rw [hconj]; simp [Matrix.trace, Fin.sum_univ_two]
  have hρ2 : ρ₂ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((-t / 2 : ℝ) : ℂ) • M := by
    dsimp only [ρ₂, ρ₁, M, t]
    rw [gibbsDensity_one_eq_bloch β ν₁ hβ]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU]
  have hρ3 : lzChannel α χ ρ₂ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((-t / 2 : ℝ) : ℂ) • lzChannel α χ M := by
    rw [hρ2, map_add, map_smul, map_smul, lzChannel_one_eq_one]
  have hdiff : lzChannel α χ ρ₂ - ρ₂ = ((-t / 2 : ℝ) : ℂ) • (lzChannel α χ M - M) := by
    rw [hρ3, hρ2]; ext i j; simp; ring
  have hMP : (M * P).trace / 2 =
      (((1 - 2 * δ) * Real.cos α -
        2 * s₂ * Real.sqrt (δ * (1 - δ)) * Real.sin α * Real.cos (s₁ * φ + χ) : ℝ) : ℂ) := by
    rw [hconj]; exact trace_lzConj_mul_lzPiDiff s₁ s₂ δ φ α χ
  have hP3 : (P * pauliMat 3).trace = ((2 * Real.cos α : ℝ) : ℂ) := by
    dsimp only [P]
    rw [lzPi_diff_eq]
    simp [pauliMat_three, TauCeti.pauli_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    ring
  have hM3 : (M * pauliMat 3).trace = ((2 * (1 - 2 * δ) : ℝ) : ℂ) := by
    rw [hconj]
    simp [pauliMat_three, TauCeti.pauli_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    ring
  rw [hdiff, twoLevelHam_one_eq_pauli, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, lzChannel_traceless α χ M hM_tr,
    Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    hMP, hP3, hM3]
  have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hid : 1 - Real.cos α ^ 2 = Real.sin α ^ 2 := by linarith
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
  calc -t / 2 * (ν₂ * (((1 - 2 * δ) * Real.cos α -
          2 * s₂ * Real.sqrt (δ * (1 - δ)) * Real.sin α * Real.cos (s₁ * φ + χ)) *
          (2 * Real.cos α) - 2 * (1 - 2 * δ)))
      = ν₂ * (2 * s₂ * Real.sqrt (δ * (1 - δ)) * Real.sin α * Real.cos α *
          Real.cos (s₁ * φ + χ) + (1 - 2 * δ) * (1 - Real.cos α ^ 2)) * t := by ring
    _ = _ := by rw [hid]; ring

/-- Appendix D exact unmonitored channel heat `⟨Q_M⟩^{um}` for literal Eq. (1040) `lzUnitaryU`:
gives `-2 √(δ(1-δ)) cos α cos(φ - χ)` rather than Eq. (1076)'s `+2 √(δ(1-δ)) cos α cos(φ + χ)`. -/
theorem unmonitoredQM_eq_literal {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ α χ β ν₁ ν₂ : ℝ)
    (hβ : β ≠ 0) :
    let U := (lzUnitaryU hδ0 hδ1 φ).1
    let ρ₁ := Matrix.gibbsDensity (twoLevelHam 1 ν₁) β⁻¹
    let ρ₂ := U * ρ₁ * Uᴴ
    Complex.re ((lzChannel α χ ρ₂ - ρ₂) * twoLevelHam 1 ν₂).trace =
      ν₂ * Real.sin α *
        (-2 * Real.sqrt (δ * (1 - δ)) * Real.cos α * Real.cos (φ - χ) +
          Real.sin α - 2 * δ * Real.sin α) * Real.tanh (β * ν₁) := by
  have hU : (lzUnitaryU hδ0 hδ1 φ).1 * (lzUnitaryU hδ0 hδ1 φ).1ᴴ = 1 :=
    unitary_mul_conjTranspose _
  have hconj := unitary_pauli3_conj (s₁ := -1) (s₂ := -1) (by norm_num) hδ0 hδ1 φ
  have hUeq : (lzUnitaryU hδ0 hδ1 φ).1 =
      !![(Real.sqrt (1 - δ) : ℂ) * Complex.exp ((-1 : ℝ) * I * φ),
        (-1 : ℝ) * (Real.sqrt δ : ℂ);
        -(-1 : ℝ) * (Real.sqrt δ : ℂ),
        (Real.sqrt (1 - δ) : ℂ) * Complex.exp (-(-1 : ℝ) * I * φ)] := by
    rw [lzUnitaryU_def, lzUnitaryUMat_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [← hUeq] at hconj
  have hres := unmonitoredQM_of_conj (lzUnitaryU hδ0 hδ1 φ).1 hU φ α χ β ν₁ ν₂ hβ hconj
  have hcos : Real.cos ((-1 : ℝ) * φ + χ) = Real.cos (φ - χ) := by
    rw [show (-1 : ℝ) * φ + χ = -(φ - χ) by ring, Real.cos_neg]
  rw [hcos] at hres
  simpa [mul_assoc] using hres

/-- Counterexample refuting literal Appendix D Eq. (1076) under literal Eq. (1040) `lzUnitaryU`
at `δ = 1 / 2, α = π / 4, φ = 0, χ = 0, β = 1, ν₁ = 1, ν₂ = 1`: literal Eq. (1040) gives
`-1 / 2 * tanh 1 < 0`, whereas Eq. (1076) gives `+1 / 2 * tanh 1 > 0`. -/
theorem erratum_eq1076_counterexample :
    ∃ (δ φ α χ β ν₁ ν₂ : ℝ),
      0 ≤ δ ∧ δ ≤ 1 ∧ 0 ≤ α ∧ α ≤ Real.pi ∧ 0 ≤ χ ∧ χ ≤ 2 * Real.pi ∧
        0 < β ∧ 0 < ν₁ ∧ 0 < ν₂ ∧
      let U := lzUnitaryUMat δ φ
      let ρ₁ := Matrix.gibbsDensity (twoLevelHam 1 ν₁) β⁻¹
      let ρ₂ := U * ρ₁ * Uᴴ
      Complex.re ((lzChannel α χ ρ₂ - ρ₂) * twoLevelHam 1 ν₂).trace ≠
        ν₂ * Real.sin α *
          (2 * Real.sqrt (δ * (1 - δ)) * Real.cos α * Real.cos (φ + χ) +
            Real.sin α - 2 * δ * Real.sin α) * Real.tanh (β * ν₁) := by
  refine ⟨1 / 2, 0, Real.pi / 4, 0, 1, 1, 1, by norm_num, by norm_num,
    by positivity, by linarith [Real.pi_pos], by norm_num, by positivity,
    by norm_num, by norm_num, by norm_num, ?_⟩
  have hlit := unmonitoredQM_eq_literal (δ := 1 / 2) (by norm_num) (by norm_num) 0
    (Real.pi / 4) 0 1 1 1 one_ne_zero
  change Complex.re ((lzChannel (Real.pi / 4) 0
      (lzUnitaryUMat (1 / 2) 0 * Matrix.gibbsDensity (twoLevelHam 1 1) 1⁻¹ *
        (lzUnitaryUMat (1 / 2) 0)ᴴ) - _) * twoLevelHam 1 1).trace ≠ _
  dsimp only at hlit
  rw [lzUnitaryU_def] at hlit
  rw [hlit]
  have hs : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hc : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsq : Real.sqrt (1 / 2 * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 * (1 - 1 / 2) : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ht : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_pos (by linarith [Real.exp_lt_exp.mpr (show (-1 : ℝ) < 1 by norm_num)])
      (Real.cosh_pos 1)
  rw [hs, hc, hsq]
  have hL : 1 * (Real.sqrt 2 / 2) * (-2 * (1 / 2) * (Real.sqrt 2 / 2) * Real.cos (0 - 0) +
      Real.sqrt 2 / 2 - 2 * (1 / 2) * (Real.sqrt 2 / 2)) * Real.tanh (1 * 1) =
      -(Real.sqrt 2 ^ 2 / 4) * Real.tanh 1 := by
    rw [sub_zero, Real.cos_zero, mul_one (1 : ℝ)]; ring
  have hR : 1 * (Real.sqrt 2 / 2) * (2 * (1 / 2) * (Real.sqrt 2 / 2) * Real.cos (0 + 0) +
      Real.sqrt 2 / 2 - 2 * (1 / 2) * (Real.sqrt 2 / 2)) * Real.tanh (1 * 1) =
      (Real.sqrt 2 ^ 2 / 4) * Real.tanh 1 := by
    rw [add_zero, Real.cos_zero, mul_one (1 : ℝ)]; ring
  rw [hL, hR, Real.sq_sqrt (by norm_num)]
  intro heq
  linarith

/-- Adjoint-convention repaired Landau–Zener expansion unitary `U_rep = (U_lit)ᴴ` matching
Eq. (1076) and `WMWUM.pdf`: `U|0⟩ = √(1-δ) e^{iφ}|0⟩ - √δ|1⟩`,
`U|1⟩ = √δ|0⟩ + √(1-δ) e^{-iφ}|1⟩`. -/
def lzUnitaryUMat_repaired (δ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (lzUnitaryUMat δ φ)ᴴ

lemma lzUnitaryUMat_repaired_def (δ φ : ℝ) :
    lzUnitaryUMat_repaired δ φ = (lzUnitaryUMat δ φ)ᴴ := by
  rw [lzUnitaryUMat_repaired]

lemma lzUnitaryUMat_repaired_eq (δ φ : ℝ) :
    lzUnitaryUMat_repaired δ φ =
      !![(Real.sqrt (1 - δ) : ℂ) * Complex.exp (I * φ), (Real.sqrt δ : ℂ);
        -(Real.sqrt δ : ℂ), (Real.sqrt (1 - δ) : ℂ) * Complex.exp (-I * φ)] := by
  rw [lzUnitaryUMat_repaired_def, lzUnitaryUMat_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, conj_exp_I_mul, conj_exp_neg_I_mul]

theorem lzUnitaryUMat_repaired_mem_unitaryGroup {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    lzUnitaryUMat_repaired δ φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp (lzUnitaryUMat_mem_unitaryGroup hδ0 hδ1 φ)
  rw [Matrix.mem_unitaryGroup_iff, lzUnitaryUMat_repaired_def, star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  simpa [star_eq_conjTranspose] using hU

/-- Repaired Landau–Zener expansion unitary `U_rep ∈ U(2)`. -/
def lzUnitaryU_repaired {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨lzUnitaryUMat_repaired δ φ, lzUnitaryUMat_repaired_mem_unitaryGroup hδ0 hδ1 φ⟩

lemma lzUnitaryU_repaired_def {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    (lzUnitaryU_repaired hδ0 hδ1 φ).1 = lzUnitaryUMat_repaired δ φ := by
  rw [lzUnitaryU_repaired]

/-- Repaired compression unitary `V_rep = C U_rep† C = U_repᵀ`. -/
def lzUnitaryVMat_repaired (δ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (lzUnitaryUMat_repaired δ φ)ᵀ

lemma lzUnitaryVMat_repaired_def (δ φ : ℝ) :
    lzUnitaryVMat_repaired δ φ = (lzUnitaryUMat_repaired δ φ)ᵀ := by
  rw [lzUnitaryVMat_repaired]

theorem lzUnitaryVMat_repaired_mem_unitaryGroup {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    lzUnitaryVMat_repaired δ φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp (lzUnitaryUMat_repaired_mem_unitaryGroup hδ0 hδ1 φ)
  have htr : (lzUnitaryUMat_repaired δ φ)ᵀ * (lzUnitaryUMat_repaired δ φ)ᵀᴴ =
      (star (lzUnitaryUMat_repaired δ φ) * lzUnitaryUMat_repaired δ φ)ᵀ := by
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, star_eq_conjTranspose, mul_comm]
  rw [Matrix.mem_unitaryGroup_iff, lzUnitaryVMat_repaired_def, star_eq_conjTranspose, htr, hU,
    Matrix.transpose_one]

/-- Repaired Landau–Zener compression unitary `V_rep ∈ U(2)`. -/
def lzUnitaryV_repaired {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨lzUnitaryVMat_repaired δ φ, lzUnitaryVMat_repaired_mem_unitaryGroup hδ0 hδ1 φ⟩

lemma lzUnitaryV_repaired_def {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    (lzUnitaryV_repaired hδ0 hδ1 φ).1 = lzUnitaryVMat_repaired δ φ := by
  rw [lzUnitaryV_repaired]

theorem deltaOf_lzUnitaryU_repaired {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    deltaOf 1 1 (lzUnitaryU_repaired hδ0 hδ1 φ) = δ := by
  rw [deltaOf_def, transProbU_def, lzUnitaryU_repaired_def, lzUnitaryUMat_repaired_eq]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hδ0]

theorem zetaOf_lzUnitaryV_repaired {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : ℝ) :
    zetaOf 1 1 (lzUnitaryV_repaired hδ0 hδ1 φ) = δ := by
  rw [zetaOf_def, transProbV_def, lzUnitaryV_repaired_def, lzUnitaryVMat_repaired_def,
    lzUnitaryUMat_repaired_eq]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hδ0]

/-- Appendix D Eq. (1076): under `lzUnitaryU_repaired`, unmonitored channel heat reproduces
Eq. (1076) verbatim. -/
theorem unmonitoredQM_repaired_eq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ α χ β ν₁ ν₂ : ℝ)
    (hβ : β ≠ 0) :
    let U := (lzUnitaryU_repaired hδ0 hδ1 φ).1
    let ρ₁ := Matrix.gibbsDensity (twoLevelHam 1 ν₁) β⁻¹
    let ρ₂ := U * ρ₁ * Uᴴ
    Complex.re ((lzChannel α χ ρ₂ - ρ₂) * twoLevelHam 1 ν₂).trace =
      ν₂ * Real.sin α *
        (2 * Real.sqrt (δ * (1 - δ)) * Real.cos α * Real.cos (φ + χ) +
          Real.sin α - 2 * δ * Real.sin α) * Real.tanh (β * ν₁) := by
  have hU : (lzUnitaryU_repaired hδ0 hδ1 φ).1 * (lzUnitaryU_repaired hδ0 hδ1 φ).1ᴴ = 1 :=
    unitary_mul_conjTranspose _
  have hconj := unitary_pauli3_conj (s₁ := 1) (s₂ := 1) (by norm_num) hδ0 hδ1 φ
  have hUeq : (lzUnitaryU_repaired hδ0 hδ1 φ).1 =
      !![(Real.sqrt (1 - δ) : ℂ) * Complex.exp ((1 : ℝ) * I * φ),
        (1 : ℝ) * (Real.sqrt δ : ℂ);
        -(1 : ℝ) * (Real.sqrt δ : ℂ),
        (Real.sqrt (1 - δ) : ℂ) * Complex.exp (-(1 : ℝ) * I * φ)] := by
    rw [lzUnitaryU_repaired_def, lzUnitaryUMat_repaired_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [← hUeq] at hconj
  have hres := unmonitoredQM_of_conj (lzUnitaryU_repaired hδ0 hδ1 φ).1 hU φ α χ β ν₁ ν₂ hβ hconj
  simpa [one_mul, mul_assoc] using hres

/-- Appendix D line 1079: at `δ = 0`, `⟨Q_M⟩^{um}` agrees with the monitored average `⟨⟨Q_M⟩⟩`. -/
theorem unmonitoredQM_repaired_zero_eq_avgQM (φ α χ β ν₁ ν₂ : ℝ) (hβ : β ≠ 0) :
    let U := (lzUnitaryU_repaired (le_refl 0) zero_le_one φ).1
    let ρ₁ := Matrix.gibbsDensity (twoLevelHam 1 ν₁) β⁻¹
    let ρ₂ := U * ρ₁ * Uᴴ
    Complex.re ((lzChannel α χ ρ₂ - ρ₂) * twoLevelHam 1 ν₂).trace =
      avgQM β ν₁ ν₂ 0 (thetaOf 1 (lzChannel α χ)) := by
  have h := unmonitoredQM_repaired_eq (le_refl 0) zero_le_one φ α χ β ν₁ ν₂ hβ
  dsimp only at h ⊢
  rw [h, avgQM_def, thetaOf_lzChannel]
  simp only [sub_zero, mul_zero, zero_mul, Real.sqrt_zero]
  ring

/-- Exact unmonitored bath heat `⟨Q_T⟩^{um} = Re Tr[(ρ₁ - ρ₄) H₁]` for the repaired
Landau–Zener pair `(lzUnitaryU_repaired, lzUnitaryV_repaired)`. -/
theorem unmonitoredQT_repaired_eq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ α χ β ν₁ : ℝ)
    (hβ : β ≠ 0) :
    let U := (lzUnitaryU_repaired hδ0 hδ1 φ).1
    let V := (lzUnitaryV_repaired hδ0 hδ1 φ).1
    let ρ₁ := Matrix.gibbsDensity (twoLevelHam 1 ν₁) β⁻¹
    let ρ₄ := V * lzChannel α χ (U * ρ₁ * Uᴴ) * Vᴴ
    Complex.re ((ρ₁ - ρ₄) * twoLevelHam 1 ν₁).trace =
      ν₁ * Real.tanh (β * ν₁) *
        (((1 - 2 * δ) * Real.cos α -
            2 * Real.sqrt (δ * (1 - δ)) * Real.sin α * Real.cos (φ + χ)) *
          ((1 - 2 * δ) * Real.cos α -
            2 * Real.sqrt (δ * (1 - δ)) * Real.sin α * Real.cos (φ - χ)) - 1) := by
  intro U V ρ₁ ρ₄
  set t : ℝ := Real.tanh (β * ν₁)
  set P := lzPi2 α χ - lzPi1 α χ
  set M := U * pauliMat 3 * Uᴴ
  set N := Vᴴ * pauliMat 3 * V
  have hU1 : U * Uᴴ = 1 := unitary_mul_conjTranspose _
  have hV1 : V * Vᴴ = 1 := unitary_mul_conjTranspose _
  have hM : M = !![((1 - 2 * δ : ℝ) : ℂ),
      ((-2 * (1 : ℝ) * Real.sqrt (δ * (1 - δ)) : ℝ) : ℂ) * Complex.exp ((1 : ℝ) * I * φ);
      ((-2 * (1 : ℝ) * Real.sqrt (δ * (1 - δ)) : ℝ) : ℂ) * Complex.exp (-(1 : ℝ) * I * φ),
      -((1 - 2 * δ : ℝ) : ℂ)] := by
    have hc := unitary_pauli3_conj (s₁ := 1) (s₂ := 1) (by norm_num) hδ0 hδ1 φ
    have hUeq : U = !![(Real.sqrt (1 - δ) : ℂ) * Complex.exp ((1 : ℝ) * I * φ),
        (1 : ℝ) * (Real.sqrt δ : ℂ);
        -(1 : ℝ) * (Real.sqrt δ : ℂ),
        (Real.sqrt (1 - δ) : ℂ) * Complex.exp (-(1 : ℝ) * I * φ)] := by
      dsimp only [U]
      rw [lzUnitaryU_repaired_def, lzUnitaryUMat_repaired_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rwa [← hUeq] at hc
  have hN : N = !![((1 - 2 * δ : ℝ) : ℂ),
      ((-2 * (1 : ℝ) * Real.sqrt (δ * (1 - δ)) : ℝ) : ℂ) * Complex.exp ((-1 : ℝ) * I * φ);
      ((-2 * (1 : ℝ) * Real.sqrt (δ * (1 - δ)) : ℝ) : ℂ) * Complex.exp (-(-1 : ℝ) * I * φ),
      -((1 - 2 * δ : ℝ) : ℂ)] := by
    have hc := unitary_pauli3_conj (s₁ := -1) (s₂ := 1) (by norm_num) hδ0 hδ1 φ
    have hVeq : Vᴴ = !![(Real.sqrt (1 - δ) : ℂ) * Complex.exp ((-1 : ℝ) * I * φ),
        (1 : ℝ) * (Real.sqrt δ : ℂ);
        -(1 : ℝ) * (Real.sqrt δ : ℂ),
        (Real.sqrt (1 - δ) : ℂ) * Complex.exp (-(-1 : ℝ) * I * φ)] := by
      dsimp only [V]
      rw [lzUnitaryV_repaired_def, lzUnitaryVMat_repaired_def, lzUnitaryUMat_repaired_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.conjTranspose_apply, conj_exp_I_mul, conj_exp_neg_I_mul]
    rw [← hVeq] at hc
    simpa [N, Matrix.conjTranspose_conjTranspose] using hc
  have hM_tr : M.trace = 0 := by rw [hM]; simp [Matrix.trace, Fin.sum_univ_two]
  have hρ4 : ρ₄ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((-t / 2 : ℝ) : ℂ) • (V * lzChannel α χ M * Vᴴ) := by
    dsimp only [ρ₄, ρ₁, M, t]
    rw [gibbsDensity_one_eq_bloch β ν₁ hβ]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU1, map_add, map_smul, lzChannel_one_eq_one, hV1]
  have hρ1 : ρ₁ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((-t / 2 : ℝ) : ℂ) • pauliMat 3 := gibbsDensity_one_eq_bloch β ν₁ hβ
  have hdiff : ρ₁ - ρ₄ = ((-t / 2 : ℝ) : ℂ) • (pauliMat 3 - V * lzChannel α χ M * Vᴴ) := by
    rw [hρ1, hρ4]; ext i j; simp; ring
  have hMP : (M * P).trace / 2 =
      (((1 - 2 * δ) * Real.cos α -
        2 * Real.sqrt (δ * (1 - δ)) * Real.sin α * Real.cos (φ + χ) : ℝ) : ℂ) := by
    rw [hM]
    simpa [mul_one, one_mul] using trace_lzConj_mul_lzPiDiff 1 1 δ φ α χ
  have hNP : (P * N).trace =
      ((2 * ((1 - 2 * δ) * Real.cos α -
        2 * Real.sqrt (δ * (1 - δ)) * Real.sin α * Real.cos (φ - χ)) : ℝ) : ℂ) := by
    rw [Matrix.trace_mul_comm, hN]
    have ht := congrArg (2 * ·) (trace_lzConj_mul_lzPiDiff (-1) 1 δ φ α χ)
    rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] at ht
    have hcos : Real.cos ((-1 : ℝ) * φ + χ) = Real.cos (φ - χ) := by
      rw [show (-1 : ℝ) * φ + χ = -(φ - χ) by ring, Real.cos_neg]
    rw [hcos] at ht
    simpa [mul_one, one_mul] using ht
  have hVP : ((V * P * Vᴴ) * pauliMat 3).trace = (P * N).trace := by
    dsimp only [N]
    calc ((V * P * Vᴴ) * pauliMat 3).trace
        = (V * (P * (Vᴴ * pauliMat 3))).trace := by simp only [Matrix.mul_assoc]
      _ = (P * (Vᴴ * pauliMat 3) * V).trace := Matrix.trace_mul_comm V _
      _ = (P * (Vᴴ * pauliMat 3 * V)).trace := by simp only [Matrix.mul_assoc]
  have h33 : (pauliMat 3 * pauliMat 3).trace = (2 : ℂ) := by
    rw [pauliMat_mul_self]; simp [Matrix.trace]
  rw [hdiff, twoLevelHam_one_eq_pauli, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, lzChannel_traceless α χ M hM_tr,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, hMP, hVP, hNP, h33]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat]
  ring

/-- `WMWUM.pdf` panels (a), (b), (e): at equal gap `ν₂ = ν₁ > 0`, `β > 0`, and non-adiabatic
parameter `δ = 3 / 4 ≥ 1 / 2`, the unmonitored repaired Landau–Zener engine extracts strictly
positive work `⟨W⟩^{um} > 0` with efficiency `0 < ⟨W⟩^{um} / ⟨Q_M⟩^{um} < 1`. -/
theorem unmonitoredW_repaired_pos_at_equal_gap {β ν₁ : ℝ} (hβ : 0 < β) (hν₁ : 0 < ν₁) :
    let δ : ℝ := 3 / 4
    let hδ0 : 0 ≤ δ := by norm_num
    let hδ1 : δ ≤ 1 := by norm_num
    let U := (lzUnitaryU_repaired hδ0 hδ1 0).1
    let V := (lzUnitaryV_repaired hδ0 hδ1 0).1
    let ρ₁ := Matrix.gibbsDensity (twoLevelHam 1 ν₁) β⁻¹
    let ρ₂ := U * ρ₁ * Uᴴ
    let ρ₃ := lzChannel (Real.pi / 4) 0 ρ₂
    let ρ₄ := V * ρ₃ * Vᴴ
    let qM := Complex.re ((ρ₃ - ρ₂) * twoLevelHam 1 ν₁).trace
    let qT := Complex.re ((ρ₁ - ρ₄) * twoLevelHam 1 ν₁).trace
    1 / 2 ≤ δ ∧ 0 < qM ∧ qT < 0 ∧ 0 < qM + qT ∧ 0 < (qM + qT) / qM ∧ (qM + qT) / qM < 1 := by
  intro δ hδ0 hδ1 U V ρ₁ ρ₂ ρ₃ ρ₄ qM qT
  have hsq : Real.sqrt (3 / 4 * (1 - 3 / 4)) = Real.sqrt 3 / 4 := by
    rw [show (3 / 4 * (1 - 3 / 4) : ℝ) = 3 / 16 by norm_num, Real.sqrt_div (by norm_num),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hQM : qM = ν₁ * Real.tanh (β * ν₁) * ((Real.sqrt 3 - 1) / 4) := by
    have h := unmonitoredQM_repaired_eq hδ0 hδ1 0 (Real.pi / 4) 0 β ν₁ ν₁ hβ.ne'
    change qM = _ at h
    rw [h, Real.sin_pi_div_four, Real.cos_pi_div_four, add_zero, Real.cos_zero, hsq]
    calc ν₁ * (Real.sqrt 2 / 2) *
          (2 * (Real.sqrt 3 / 4) * (Real.sqrt 2 / 2) * 1 + Real.sqrt 2 / 2 -
            2 * (3 / 4) * (Real.sqrt 2 / 2)) * Real.tanh (β * ν₁)
        = ν₁ * Real.tanh (β * ν₁) * (Real.sqrt 2 ^ 2 * (Real.sqrt 3 - 1) / 8) := by ring
      _ = ν₁ * Real.tanh (β * ν₁) * ((Real.sqrt 3 - 1) / 4) := by rw [h2]; ring
  have hQT : qT = ν₁ * Real.tanh (β * ν₁) * ((Real.sqrt 3 - 2) / 4) := by
    have h := unmonitoredQT_repaired_eq hδ0 hδ1 0 (Real.pi / 4) 0 β ν₁ hβ.ne'
    change qT = _ at h
    dsimp only [δ] at h
    rw [h, Real.sin_pi_div_four, Real.cos_pi_div_four, add_zero, sub_zero, Real.cos_zero, hsq]
    calc ν₁ * Real.tanh (β * ν₁) *
          (((1 - 2 * (3 / 4)) * (Real.sqrt 2 / 2) -
              2 * (Real.sqrt 3 / 4) * (Real.sqrt 2 / 2) * 1) *
            ((1 - 2 * (3 / 4)) * (Real.sqrt 2 / 2) -
              2 * (Real.sqrt 3 / 4) * (Real.sqrt 2 / 2) * 1) - 1)
        = ν₁ * Real.tanh (β * ν₁) *
            ((Real.sqrt 2 ^ 2 * (Real.sqrt 3 ^ 2 + 2 * Real.sqrt 3 + 1) / 16) - 1) := by ring
      _ = ν₁ * Real.tanh (β * ν₁) * ((Real.sqrt 3 - 2) / 4) := by
          rw [h2, Real.sq_sqrt (by norm_num)]; ring
  have ht : 0 < Real.tanh (β * ν₁) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    have hp : 0 < β * ν₁ := mul_pos hβ hν₁
    exact div_pos (by linarith [Real.exp_lt_exp.mpr (by linarith : -(β * ν₁) < β * ν₁)])
      (Real.cosh_pos (β * ν₁))
  have hs3_gt : 3 / 2 < Real.sqrt 3 := by
    have h9 : (3 / 2 : ℝ) ^ 2 < 3 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) h9
  have hs3_lt2 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hqM_pos : 0 < qM := by
    rw [hQM]; exact mul_pos (mul_pos hν₁ ht) (by linarith)
  have hqT_neg : qT < 0 := by
    rw [hQT]
    exact mul_neg_of_pos_of_neg (mul_pos hν₁ ht) (by linarith)
  have hW_pos : 0 < qM + qT := by
    rw [hQM, hQT]
    have heq : ν₁ * Real.tanh (β * ν₁) * ((Real.sqrt 3 - 1) / 4) +
        ν₁ * Real.tanh (β * ν₁) * ((Real.sqrt 3 - 2) / 4) =
        ν₁ * Real.tanh (β * ν₁) * ((2 * Real.sqrt 3 - 3) / 4) := by ring
    rw [heq]
    exact mul_pos (mul_pos hν₁ ht) (by linarith)
  refine ⟨by norm_num, hqM_pos, hqT_neg, hW_pos, div_pos hW_pos hqM_pos, ?_⟩
  rw [div_lt_one hqM_pos]
  linarith

end Papers.arxiv_2305_10285
