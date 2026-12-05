module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wu, "Topological invariant of multilayer
   Haldane models with irregular stackings", arXiv:2302.00307 (v1),
   https://arxiv.org/abs/2302.00307v1, DOI: https://doi.org/10.1088/1361-648X/acdbf6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00307.Models
public import Papers.arxiv_2302_00307.PhaseTransitions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Source Statement Discrepancies, Counterexamples, and Sharp Repairs

Formalizes concrete genuine-carrier counterexamples and sharp mathematical repairs for the
statement discrepancies in `arXiv:2302.00307v1` under standard Lean axioms:
1. Missing factor `1 / 2` in the chiral interlayer hopping Pauli expansion
   (compiled Eq. (13)): `t • (σ₁ ± i σ₂)` has off-diagonal entry `2 t` instead of `t`.
2. Zero-mode breakdown in the naïve `sgn(E_i^G)` eigenvector map
   (compiled Eqs. (33)–(34) and p. 10): at `E_i^G = 0`, `h₃ ≠ 0`, `Real.sign 0 = 0` gives
   `E_i^H = 0` violating `(E_i^H)^2 = h₃^2`, and even replacing `sgn(0)` by `+1` sends
   `H₃`-eigenvectors with eigenvalue `-h₃` to `0`; repaired by decomposing `ker H_G` into
   `(H₃ ± h₃ I)`-eigenspaces.
3. Conjugation sign swap in AA-stacked bilayer Haldane diagonalization
   (compiled Eq. (48)): for `S = (1 / √2) (I - i σ₂) ⊗ I`, `S H^2_{AA} S⁻¹ = diag(H₁ - t I,
   H₁ + t I)`, whereas `S⁻¹ H^2_{AA} S = diag(H₁ + t I, H₁ - t I)`.
4. Large-coupling limit typo in  (compiled Eq. (63)):
   `√(h₁² + h₂²)^J / t_⊥^(J - 1) → 0` holds in the limit `t_⊥ → ∞` (for `J ≥ 2`), whereas
   as `t_⊥ → 0` it diverges to `∞` when `h₁² + h₂² > 0`.

## Main declarations

* `erratum_matht_factor_half`, `erratum_matht_factor_half_repair`: counterexample and repaired
  Pauli expansion for chiral interlayer hopping.
* `erratum_zero_energy_correspondence`, `erratum_zero_energy_correspondence_repair`: concrete
  `2 × 2` Hermitian counterexamples at `E_G = 0` and exact `H₃`-eigenspace-splitting repair.
* `erratum_aa_similarity_sign`, `erratum_aa_similarity_sign_repair`: concrete `4 × 4`
  counterexample at `(h₁, h₂, h₃, t) = (0, 0, 1, 1)` and repaired similarity identities.
* `erratum_abc_limit_atZero`, `erratum_abc_limit_atTop_repair`: divergence as `t_⊥ → 0⁺` and
  repaired asymptotic vanishing as `t_⊥ → ∞` for `J ≥ 2`.

## Source correspondence

*  (compiled Eq. (13)): `erratum_matht_factor_half`,
  `erratum_matht_factor_half_repair`.
*  (compiled Eqs. (33)–(34) and p. 10): `erratum_zero_energy_correspondence`,
  `erratum_zero_energy_correspondence_repair`.
*  (compiled Eq. (48)): `erratum_aa_similarity_sign`,
  `erratum_aa_similarity_sign_repair`.
*  (compiled Eq. (63)): `erratum_abc_limit_atZero`, `erratum_abc_limit_atTop_repair`.
-/

public section

namespace Papers.arxiv_2302_00307

open Complex Filter Matrix
open scoped Kronecker Matrix Topology

/-! ### 1. Missing Factor `1 / 2` in Chiral Interlayer Hopping -/

/-- Counterexample to `t (σ₁ + i σ₂) = t_{αβ}`: at `t = 1`, the `(0, 1)` entry of
`t • (σ₁ + i σ₂)` is `2`, whereas `stackingHopping true 1` has `(0, 1)` entry `1`. -/
theorem erratum_matht_factor_half :
    ∃ t : ℂ, t ≠ 0 ∧ t • (sigma1 + I • sigma2) ≠ stackingHopping true t := by
  refine ⟨1, one_ne_zero, fun h ↦ ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  simp only [Matrix.smul_apply, Matrix.add_apply, sigma1_apply, sigma2_apply,
    stackingHopping_apply, interlayerHopping_apply, ↓reduceIte, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, one_mul] at h01
  have h2 : (2 : ℂ) = 1 := by
    calc
      (2 : ℂ) = 1 + I * (-I) := by linear_combination Complex.I_sq
      _ = 1 := h01
  norm_num at h2

/-- Sharp repair for the chiral interlayer hopping Pauli expansion: `stackingHopping true t` and
`stackingHopping false t` equal `(t / 2) • (σ₁ ± i σ₂)`. -/
theorem erratum_matht_factor_half_repair (t : ℂ) :
    stackingHopping true t = (t / 2) • (sigma1 + I • sigma2) ∧
      stackingHopping false t = (t / 2) • (sigma1 - I • sigma2) :=
  ⟨stackingHopping_true_eq t, stackingHopping_false_eq t⟩

/-! ### 2. Zero-Energy Eigenstate Correspondence Breakdown and Kernel Splitting -/

/-- Counterexamples to the naïve `E_i^H = sgn(E_i^G) √(h₃² + (E_i^G)²)` and
`ψ_i^H = (H_H + sgn(E_i^G) √(h₃² + (E_i^G)²)) ψ_i^G` correspondence at `H_G = 0`, `h₃ = 1 ≠ 0`:
1. With `sgn(0) = 0`, `sgn(0) √(1² + 0²) = 0 ≠ ±1`, and `0 ∉ spectrum ℝ (H_G + H_3)`.
2. Even replacing `sgn(0)` by `+1`, for `H_G' = 0`, `H_3 = σ₃`, `ψ_G' = ![0, 1]`, we have
   `ψ_G' ≠ 0` and `H_G' *ᵥ ψ_G' = 0`, yet `(H_G' + H_3 + 1 • I₂) *ᵥ ψ_G' = 0`. -/
theorem erratum_zero_energy_correspondence :
    let sgn : ℝ → ℝ := fun x ↦ if 0 < x then 1 else if x < 0 then -1 else 0
    (let H_G : Matrix (Fin 2) (Fin 2) ℂ := 0
     let H_3 : Matrix (Fin 2) (Fin 2) ℂ := (1 : ℂ) • sigma3
     let ψ_G : Fin 2 → ℂ := ![0, 1]
     H_G.IsHermitian ∧ H_3.IsHermitian ∧
       H_G * H_3 + H_3 * H_G = 0 ∧
       H_3 * H_3 = ((1 : ℝ) ^ 2 : ℂ) • 1 ∧
       ψ_G ≠ 0 ∧
       (H_G - (0 : ℂ) • 1) *ᵥ ψ_G = 0 ∧
       (sgn 0 * Real.sqrt ((1 : ℝ) ^ 2 + 0 ^ 2)) ^ 2 ≠ (1 : ℝ) ^ 2 + 0 ^ 2 ∧
       0 ∉ spectrum ℝ (H_G + H_3)) ∧
    (let H_G' : Matrix (Fin 2) (Fin 2) ℂ := 0
     let H_3 : Matrix (Fin 2) (Fin 2) ℂ := (1 : ℂ) • sigma3
     let ψ_G' : Fin 2 → ℂ := ![0, 1]
     H_G'.IsHermitian ∧ H_3.IsHermitian ∧
       H_G' * H_3 + H_3 * H_G' = 0 ∧
       H_3 * H_3 = ((1 : ℝ) ^ 2 : ℂ) • 1 ∧
       ψ_G' ≠ 0 ∧
       (H_G' - (0 : ℂ) • 1) *ᵥ ψ_G' = 0 ∧
       (H_G' + H_3 + (1 : ℂ) • 1) *ᵥ ψ_G' = 0) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · refine ⟨Matrix.isHermitian_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using isHermitian_sigma3
    · simp
    · simp
    · intro h
      have h1 := congrFun h 1
      simp at h1
    · simp
    · norm_num
    · rw [mem_spectrum_real_iff_det_sub_eq_zero, Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        sigma3_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero]
      norm_num
  · refine ⟨Matrix.isHermitian_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using isHermitian_sigma3
    · simp
    · simp
    · intro h
      have h1 := congrFun h 1
      simp at h1
    · simp
    · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Sharp repair on `ker H_G` when `h₃ ≠ 0`: for any nonzero `ψ_G ∈ ker H_G`, the `H₃`-chiral
projections `ψ_± = (H₃ ± h₃ I) ψ_G` satisfy `(H_G + H_3 ∓ h₃ I) ψ_± = 0` with at least one of
`ψ_+`, `ψ_-` nonzero; moreover, if `H₃ ψ_G = (s h₃) ψ_G` (`s ∈ {1, -1}`), then
`(H_G + H_3 + s h₃ I) ψ_G ≠ 0` is an eigenvector of `H_G + H_3` with eigenvalue `s h₃`. -/
theorem erratum_zero_energy_correspondence_repair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H_G H_3 : Matrix ι ι ℂ) (h₃ : ℝ) (hh₃ : h₃ ≠ 0)
    (hanti : H_G * H_3 + H_3 * H_G = 0)
    (hsq : H_3 * H_3 = ((h₃ ^ 2 : ℝ) : ℂ) • 1)
    {ψ_G : ι → ℂ} (hψ_ne : ψ_G ≠ 0) (hψ_ker : H_G *ᵥ ψ_G = 0) :
    let ψ_plus : ι → ℂ := H_3 *ᵥ ψ_G + (h₃ : ℂ) • ψ_G
    let ψ_minus : ι → ℂ := H_3 *ᵥ ψ_G - (h₃ : ℂ) • ψ_G
    (H_G + H_3 - (h₃ : ℂ) • 1) *ᵥ ψ_plus = 0 ∧
      (H_G + H_3 - ((-h₃ : ℝ) : ℂ) • 1) *ᵥ ψ_minus = 0 ∧
      (ψ_plus ≠ 0 ∨ ψ_minus ≠ 0) ∧
      (∀ s : ℝ, (s = 1 ∨ s = -1) → H_3 *ᵥ ψ_G = ((s * h₃ : ℝ) : ℂ) • ψ_G →
        let ψ_H : ι → ℂ := (H_G + H_3 + ((s * h₃ : ℝ) : ℂ) • 1) *ᵥ ψ_G
        ψ_H ≠ 0 ∧ (H_G + H_3 - ((s * h₃ : ℝ) : ℂ) • 1) *ᵥ ψ_H = 0) := by
  dsimp only
  have hHG3 : H_G *ᵥ (H_3 *ᵥ ψ_G) = 0 := by
    have hmul : (H_G * H_3 + H_3 * H_G) *ᵥ ψ_G = 0 := by rw [hanti, Matrix.zero_mulVec]
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hψ_ker,
      Matrix.mulVec_zero, add_zero] at hmul
    exact hmul
  have hH33 : H_3 *ᵥ (H_3 *ᵥ ψ_G) = ((h₃ ^ 2 : ℝ) : ℂ) • ψ_G := by
    rw [Matrix.mulVec_mulVec, hsq, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul]
    have h1 := congrFun hψ_ker i
    have h2 := congrFun hHG3 i
    have h3 := congrFun hH33 i
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_pow] at h1 h2 h3
    linear_combination h2 + (h₃ : ℂ) * h1 + h3
  · ext i
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, Complex.ofReal_neg]
    have h1 := congrFun hψ_ker i
    have h2 := congrFun hHG3 i
    have h3 := congrFun hH33 i
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_pow] at h1 h2 h3
    linear_combination h2 - (h₃ : ℂ) * h1 + h3
  · by_cases hp : H_3 *ᵥ ψ_G + (h₃ : ℂ) • ψ_G = 0
    · right
      intro hm
      have hdiff : ((2 * h₃ : ℝ) : ℂ) • ψ_G = 0 := by
        ext i
        have hip := congrFun hp i
        have him := congrFun hm i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          Complex.ofReal_mul, Complex.ofReal_ofNat] at hip him ⊢
        linear_combination hip - him
      have h2ne : ((2 * h₃ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hh₃
      exact hψ_ne (smul_eq_zero.mp hdiff |>.resolve_left h2ne)
    · exact Or.inl hp
  · intro s hs heig
    have hψH_eq : (H_G + H_3 + ((s * h₃ : ℝ) : ℂ) • 1) *ᵥ ψ_G = ((2 * s * h₃ : ℝ) : ℂ) • ψ_G := by
      ext i
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have h1 := congrFun hψ_ker i
      have h2 := congrFun heig i
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul] at h1 h2
      linear_combination h1 + h2
    refine ⟨?_, ?_⟩
    · rw [hψH_eq]
      intro hzero
      have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      have hcne : ((2 * s * h₃ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hsne) hh₃
      exact hψ_ne (smul_eq_zero.mp hzero |>.resolve_left hcne)
    · rw [hψH_eq, Matrix.mulVec_smul]
      have heig_tot : (H_G + H_3 - ((s * h₃ : ℝ) : ℂ) • 1) *ᵥ ψ_G = 0 := by
        ext i
        simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        have h1 := congrFun hψ_ker i
        have h2 := congrFun heig i
        simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
        linear_combination h1 + h2
      rw [heig_tot, smul_zero]

/-! ### 3. Similarity Conjugation Sign Swap in AA Bilayer Haldane -/

/-- Counterexample to `S H^2_{AA} S⁻¹ = diag(H₁ + t I₂, H₁ - t I₂)`:
at `(h₁, h₂, h₃, t) = (0, 0, 1, 1)`, entry `((0, 0), (0, 0))` of `S H^2_{AA} S⁻¹` is `0`, whereas
entry `((0, 0), (0, 0))` of `diag(H₁ + t I₂, H₁ - t I₂)` is `2`. -/
theorem erratum_aa_similarity_sign :
    aaSimilarityMatrix * aaBilayerHaldane 0 0 1 1 * aaSimilarityMatrix⁻¹ ≠
      blockDiagLayers ![monolayerHaldane 0 0 1 + (1 : ℂ) • 1,
        monolayerHaldane 0 0 1 - (1 : ℂ) • 1] := by
  intro h
  rw [inv_aaSimilarityMatrix, aaSimilarityMatrix_mul_aaBilayerHaldane_mul_conjTranspose] at h
  have h00 := congrFun (congrFun h (0, 0)) (0, 0)
  simp only [blockDiagLayers_apply, ↓reduceIte, Matrix.sub_apply, Matrix.add_apply,
    monolayerHaldane_eq, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.cons_val_zero, smul_eq_mul, Complex.ofReal_one, one_mul] at h00
  norm_num at h00

/-- Sharp repair for the AA-stacked bilayer Haldane similarity conjugation:
`S⁻¹ H^2_{AA} S = diag(H₁ + t I₂, H₁ - t I₂)` and `S H^2_{AA} S⁻¹ = diag(H₁ - t I₂, H₁ + t I₂)`. -/
theorem erratum_aa_similarity_sign_repair (h₁ h₂ h₃ t : ℝ) :
    aaSimilarityMatrix⁻¹ * aaBilayerHaldane h₁ h₂ h₃ t * aaSimilarityMatrix =
        blockDiagLayers ![monolayerHaldane h₁ h₂ h₃ + (t : ℂ) • 1,
          monolayerHaldane h₁ h₂ h₃ - (t : ℂ) • 1] ∧
      aaSimilarityMatrix * aaBilayerHaldane h₁ h₂ h₃ t * aaSimilarityMatrix⁻¹ =
        blockDiagLayers ![monolayerHaldane h₁ h₂ h₃ - (t : ℂ) • 1,
          monolayerHaldane h₁ h₂ h₃ + (t : ℂ) • 1] := by
  rw [inv_aaSimilarityMatrix]
  exact ⟨conjTranspose_mul_aaBilayerHaldane_mul_aaSimilarityMatrix h₁ h₂ h₃ t,
    aaSimilarityMatrix_mul_aaBilayerHaldane_mul_conjTranspose h₁ h₂ h₃ t⟩

/-! ### 4. Large-Coupling Limit Variable in Effective ABC Eigenvalues -/

/-- Counterexample showing that for `J ≥ 2` and `h₁² + h₂² > 0`, the effective ABC eigenvalue
magnitude `√(h₁² + h₂²)^J / t_⊥^(J - 1)` diverges to `+∞` (and in particular does not converge to
`0`) as `t_⊥ → 0⁺`. -/
theorem erratum_abc_limit_atZero (J : ℕ) (hJ : 2 ≤ J) {h₁ h₂ : ℝ} (hh : 0 < h₁ ^ 2 + h₂ ^ 2) :
    Tendsto (fun t_perp : ℝ ↦ Real.sqrt (h₁ ^ 2 + h₂ ^ 2) ^ J / t_perp ^ (J - 1))
      (𝓝[>] 0) atTop := by
  have hnum : 0 < Real.sqrt (h₁ ^ 2 + h₂ ^ 2) ^ J :=
    pow_pos (Real.sqrt_pos.mpr hh) J
  have hpow : Tendsto (fun t_perp : ℝ ↦ t_perp ^ (J - 1)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_pow (J - 1) : Continuous fun x : ℝ ↦ x ^ (J - 1)).tendsto'
        0 0 (zero_pow (by omega))).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun t ht ↦ pow_pos ht (J - 1))
  exact Tendsto.const_mul_atTop hnum (tendsto_inv_nhdsGT_zero.comp hpow)

/-- Sharp repair for the effective ABC eigenvalue asymptotics: for `J ≥ 2`,
`√(h₁² + h₂²)^J / t_⊥^(J - 1) → 0` as `t_⊥ → ∞`. -/
theorem erratum_abc_limit_atTop_repair (J : ℕ) (h₁ h₂ : ℝ) (hJ : 2 ≤ J) :
    Tendsto (fun t_perp : ℝ ↦ Real.sqrt (h₁ ^ 2 + h₂ ^ 2) ^ J / t_perp ^ (J - 1))
      atTop (nhds 0) :=
  tendsto_abcEffectiveEigenvalue_atTop J h₁ h₂ hJ

end Papers.arxiv_2302_00307
