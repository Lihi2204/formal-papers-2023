module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Jian Chen, Tony Q. S. Quek, "Dynamic MIMO Architecture Design for Near-Field Communications",
   arXiv:2312.15757 (v1), https://arxiv.org/abs/2312.15757. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15757.DiscretePLIBeamformer

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PLI EVD Identities, Stream Selection (Eq. `(41)`), and Bisection Monotonicity (Eq. `(42)`)

This module formalizes the eigenvalue decomposition (EVD) identities, closed-form stream-selection
rule, joint Lagrangian optimality, and Bisection transmit-power monotonicity for Block 2
`{Wbar_k, T_k}` of the PLI algorithm from Section 4.B.2 (Eqs. `(40)`–`(42)`, `L485`–`516`) of
Zhang–Liu–Wang–Chen–Quek, *"Dynamic MIMO Architecture Design for Near-Field Communications"*
(`arXiv:2312.15757v1`). All results are proved under standard Lean axioms.

## Main declarations

- **EVD identities (Eqs. `(40)`, `(42)`)**: `pli_norm_sq_optimalStreamBeamformer_eq_evd`,
  `pli_quadratic_sub_two_re_eq_evd`, `pli_aw_quadratic_sub_two_re_eq_evd`.
- **Stream selection & joint optimality (Eq. `(41)`)**: `pliStreamContribution`,
  `pliStreamContribution_nonpos`, `pliOptimalStreamSelection`,
  `pliOptimalStreamSelection_minimizes`, `pliJointStreamwiseLagrangian_optimal`.
- **Bisection power monotonicity (Eq. `(42)`)**: `pliBisectionPowerSum`,
  `pliBisectionPowerSum_antitone`.

## Source correspondence

- `NF_MIIMO.tex` (`arXiv:2312.15757v1`, Section 4.B.2):
  - EVD quadratic-linear and power identities (`(40)`, `(42)`, `L485`–`516`):
    `pli_norm_sq_optimalStreamBeamformer_eq_evd`, `pli_quadratic_sub_two_re_eq_evd`,
    `pli_aw_quadratic_sub_two_re_eq_evd`, `pliBisectionPowerSum`, `pliBisectionPowerSum_antitone`.
  - Stream selection rule `T_k^{[j,j]}` (`(41)`, `L501`–`511`):
    `pliStreamContribution`, `pliOptimalStreamSelection`, `pliOptimalStreamSelection_minimizes`,
    `pliJointStreamwiseLagrangian_optimal`.

In the EVD evaluation of `(P3.4)` (`pli_quadratic_sub_two_re_eq_evd`), the penalty-augmented
Gram matrix `pliPenaltyGram A_W ϱ = (1 / (2ϱ)) I_{M_t} + A_W` yields the eigenvalue numerator
`J^{[i,i]} + (1 + 4ϱξ)/(2ϱ)` (whereas `pli_aw_quadratic_sub_two_re_eq_evd` records the
`A_W`-only form `J^{[i,i]} + (1 + 2ϱξ)/ϱ`). The stream-selection rule
`pliOptimalStreamSelection` pairs the nonpositive stream contribution `pliStreamContribution`
with the double-shifter hardware power coefficient `P_{RF} + 2 M_t P_A`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_15757

open Complex Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

/-! ### 1. EVD Identities and Stream Contribution (Eqs. `(40)`–`(42)`) -/

section PliEVDAndSelection

private lemma pliLagrangianGram_inv_eq_evd {mt : ℕ}
    {A_W : Matrix (Fin mt) (Fin mt) ℂ} (hA : A_W.PosSemidef) {ϱ ξ : ℝ} (hϱ : 0 < ϱ) (hξ : 0 < ξ) :
    let hAh := hA.isHermitian
    let G : Matrix (Fin mt) (Fin mt) ℂ := hAh.eigenvectorUnitary
    let J : Fin mt → ℝ := hAh.eigenvalues
    ((((1 + 2 * ϱ * ξ) / (2 * ϱ) : ℝ) : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) + A_W)⁻¹ =
      G * Matrix.diagonal (fun i ↦ (((J i + (1 + 2 * ϱ * ξ) / (2 * ϱ))⁻¹ : ℝ) : ℂ)) * Gᴴ := by
  dsimp only
  let hAh := hA.isHermitian
  let G : Matrix (Fin mt) (Fin mt) ℂ := hAh.eigenvectorUnitary
  let J : Fin mt → ℝ := hAh.eigenvalues
  let lam : ℝ := (1 + 2 * ϱ * ξ) / (2 * ϱ)
  have hlam : 0 < lam := by positivity
  have hGGh : G * Gᴴ = 1 := Unitary.coe_mul_star_self _
  have hGhG : Gᴴ * G = 1 := Unitary.coe_star_mul_self _
  have hA_spec : A_W = G * Matrix.diagonal (RCLike.ofReal ∘ J) * Gᴴ := by
    simpa [G, J, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hAh.spectral_theorem
  have hB_spec :
      (((1 + 2 * ϱ * ξ) / (2 * ϱ) : ℝ) : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) + A_W =
        G * Matrix.diagonal (fun i ↦ ((J i + lam : ℝ) : ℂ)) * Gᴴ := by
    change ((lam : ℝ) : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) + A_W = _
    rw [hA_spec]
    have hd : Matrix.diagonal (fun _ : Fin mt ↦ ((lam : ℝ) : ℂ)) =
        (lam : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    have h1 : (lam : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) =
        G * Matrix.diagonal (fun _ ↦ ((lam : ℝ) : ℂ)) * Gᴴ := by
      rw [hd]
      calc (lam : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ)
          = (lam : ℂ) • (G * 1 * Gᴴ) := by rw [Matrix.mul_one, hGGh]
        _ = G * ((lam : ℂ) • 1) * Gᴴ := by simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    congr 2; ext i; simp [add_comm]
  refine Matrix.inv_eq_left_inv ?_
  rw [hB_spec]
  calc (G * Matrix.diagonal (fun i ↦ (((J i + lam)⁻¹ : ℝ) : ℂ)) * Gᴴ) *
        (G * Matrix.diagonal (fun i ↦ ((J i + lam : ℝ) : ℂ)) * Gᴴ)
      = G * (Matrix.diagonal (fun i ↦ (((J i + lam)⁻¹ : ℝ) : ℂ)) * (Gᴴ * G) *
          Matrix.diagonal (fun i ↦ ((J i + lam : ℝ) : ℂ))) * Gᴴ := by
          simp only [Matrix.mul_assoc]
    _ = G * (Matrix.diagonal (fun i ↦ (((J i + lam)⁻¹ : ℝ) : ℂ)) *
          Matrix.diagonal (fun i ↦ ((J i + lam : ℝ) : ℂ))) * Gᴴ := by
          rw [hGhG, Matrix.mul_one]
    _ = G * 1 * Gᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hdiag1 : Matrix.diagonal (fun i : Fin mt ↦
              (((J i + lam)⁻¹ : ℝ) : ℂ) * ((J i + lam : ℝ) : ℂ)) = 1 := by
            rw [← Matrix.diagonal_one]; congr 1; ext i
            have hpos : 0 < J i + lam := add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hlam
            rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
          rw [hdiag1]
    _ = 1 := by rw [Matrix.mul_one, hGGh]

private lemma unitary_sum_norm_sq_pli {mt : ℕ} {G : Matrix (Fin mt) (Fin mt) ℂ}
    (hGhG : Gᴴ * G = 1) (u : Fin mt → ℂ) :
    ∑ m : Fin mt, ‖(G *ᵥ u) m‖ ^ 2 = ∑ i : Fin mt, ‖u i‖ ^ 2 := by
  have h1 : ∀ v : Fin mt → ℂ, (star v ⬝ᵥ v).re = ∑ i : Fin mt, ‖v i‖ ^ 2 := by
    intro v
    have hitem : ∀ i : Fin mt, (star (v i) * v i).re = ‖v i‖ ^ 2 := by
      intro i; rw [← starRingEnd_apply, Complex.conj_mul']; norm_cast
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, hitem]
  have hquad : star (G *ᵥ u) ⬝ᵥ (G *ᵥ u) = star u ⬝ᵥ u := by
    calc star (G *ᵥ u) ⬝ᵥ (G *ᵥ u) = (star u ᵥ* Gᴴ) ⬝ᵥ (G *ᵥ u) := by rw [Matrix.star_mulVec]
      _ = star u ⬝ᵥ (Gᴴ *ᵥ (G *ᵥ u)) := (Matrix.dotProduct_mulVec (star u) Gᴴ (G *ᵥ u)).symm
      _ = star u ⬝ᵥ ((Gᴴ * G) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = star u ⬝ᵥ u := by rw [hGhG, Matrix.one_mulVec]
  rw [← h1 (G *ᵥ u), hquad, h1 u]

/-- **EVD stream transmit power identity (Eq. `(42)`)**: for `0 < ϱ` and `0 < ξ`,
`∑_m ‖w̄_{j,k}^*(ξ)_m‖^2 = ∑_{i=1}^{M_t} ‖(G^H m_{j,k})_i‖^2 / (J^{[i,i]} + (1 + 2ϱξ)/(2ϱ))^2`. -/
theorem pli_norm_sq_optimalStreamBeamformer_eq_evd {mt : ℕ}
    {A_W : Matrix (Fin mt) (Fin mt) ℂ} (hA : A_W.PosSemidef)
    (m_vec : Fin mt → ℂ) {ϱ ξ : ℝ} (hϱ : 0 < ϱ) (hξ : 0 < ξ) :
    let hAh := hA.isHermitian
    let G : Matrix (Fin mt) (Fin mt) ℂ := hAh.eigenvectorUnitary
    let J : Fin mt → ℝ := hAh.eigenvalues
    ∑ m : Fin mt, ‖pliOptimalStreamBeamformer A_W m_vec ϱ ξ m‖ ^ 2 =
      ∑ i : Fin mt, ‖(Gᴴ *ᵥ m_vec) i‖ ^ 2 / (J i + (1 + 2 * ϱ * ξ) / (2 * ϱ)) ^ 2 := by
  dsimp only
  let hAh := hA.isHermitian
  let G : Matrix (Fin mt) (Fin mt) ℂ := hAh.eigenvectorUnitary
  let J : Fin mt → ℝ := hAh.eigenvalues
  let lam : ℝ := (1 + 2 * ϱ * ξ) / (2 * ϱ)
  have hlam : 0 < lam := by positivity
  have hGhG : Gᴴ * G = 1 := Unitary.coe_star_mul_self _
  let Dinv := Matrix.diagonal (fun i : Fin mt ↦ (((J i + lam)⁻¹ : ℝ) : ℂ))
  have hw : pliOptimalStreamBeamformer A_W m_vec ϱ ξ = G *ᵥ (Dinv *ᵥ (Gᴴ *ᵥ m_vec)) := by
    rw [pliOptimalStreamBeamformer_def, pliLagrangianGram_inv_eq_evd hA hϱ hξ]
    dsimp only [G, J, Dinv, lam]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hw, unitary_sum_norm_sq_pli hGhG]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < J i + lam := add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hlam
  simp only [Dinv, Matrix.mulVec_diagonal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  rw [mul_pow, inv_pow, div_eq_inv_mul, mul_comm]

private lemma pli_evd_quad_and_lin {mt : ℕ}
    {A_W : Matrix (Fin mt) (Fin mt) ℂ} (hA : A_W.PosSemidef)
    (m_vec : Fin mt → ℂ) {ϱ ξ : ℝ} (hϱ : 0 < ϱ) (hξ : 0 < ξ) :
    let hAh := hA.isHermitian
    let G : Matrix (Fin mt) (Fin mt) ℂ := hAh.eigenvectorUnitary
    let J : Fin mt → ℝ := hAh.eigenvalues
    let wstar := pliOptimalStreamBeamformer A_W m_vec ϱ ξ
    (star wstar ⬝ᵥ (A_W *ᵥ wstar)).re =
        ∑ i : Fin mt,
          ‖(Gᴴ *ᵥ m_vec) i‖ ^ 2 * J i / (J i + (1 + 2 * ϱ * ξ) / (2 * ϱ)) ^ 2 ∧
      (star wstar ⬝ᵥ m_vec).re =
        ∑ i : Fin mt,
          ‖(Gᴴ *ᵥ m_vec) i‖ ^ 2 / (J i + (1 + 2 * ϱ * ξ) / (2 * ϱ)) := by
  dsimp only
  let hAh := hA.isHermitian
  let G : Matrix (Fin mt) (Fin mt) ℂ := hAh.eigenvectorUnitary
  let J : Fin mt → ℝ := hAh.eigenvalues
  let lam : ℝ := (1 + 2 * ϱ * ξ) / (2 * ϱ)
  have hGhG : Gᴴ * G = 1 := Unitary.coe_star_mul_self _
  have hA_spec : A_W = G * Matrix.diagonal (RCLike.ofReal ∘ J) * Gᴴ := by
    simpa [G, J, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hAh.spectral_theorem
  let Dinv := Matrix.diagonal (fun i : Fin mt ↦ (((J i + lam)⁻¹ : ℝ) : ℂ))
  let g : Fin mt → ℂ := Gᴴ *ᵥ m_vec
  let u : Fin mt → ℂ := Dinv *ᵥ g
  have hw : pliOptimalStreamBeamformer A_W m_vec ϱ ξ = G *ᵥ u := by
    rw [pliOptimalStreamBeamformer_def, pliLagrangianGram_inv_eq_evd hA hϱ hξ]
    dsimp only [G, J, Dinv, lam, u, g]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  constructor
  · have hAGu : A_W *ᵥ (G *ᵥ u) = G *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ J) *ᵥ u) := by
      rw [hA_spec]
      calc (G * Matrix.diagonal (RCLike.ofReal ∘ J) * Gᴴ) *ᵥ (G *ᵥ u)
          = ((G * Matrix.diagonal (RCLike.ofReal ∘ J) * Gᴴ) * G) *ᵥ u :=
              Matrix.mulVec_mulVec _ _ _
        _ = (G * Matrix.diagonal (RCLike.ofReal ∘ J) * (Gᴴ * G)) *ᵥ u := by
              simp only [Matrix.mul_assoc]
        _ = (G * Matrix.diagonal (RCLike.ofReal ∘ J)) *ᵥ u := by rw [hGhG, Matrix.mul_one]
        _ = G *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ J) *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
    have hdot : star (G *ᵥ u) ⬝ᵥ (A_W *ᵥ (G *ᵥ u)) =
        star u ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ J) *ᵥ u) := by
      rw [hAGu]
      calc star (G *ᵥ u) ⬝ᵥ (G *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ J) *ᵥ u))
          = (star u ᵥ* Gᴴ) ⬝ᵥ (G *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ J) *ᵥ u)) := by
              rw [Matrix.star_mulVec]
        _ = star u ⬝ᵥ (Gᴴ *ᵥ (G *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ J) *ᵥ u))) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star u ⬝ᵥ ((Gᴴ * G) *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ J) *ᵥ u)) := by
              rw [Matrix.mulVec_mulVec]
        _ = star u ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ J) *ᵥ u) := by
              rw [hGhG, Matrix.one_mulVec]
    rw [hw, hdot, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui : u i = (((J i + lam)⁻¹ : ℝ) : ℂ) * g i := by simp [u, Dinv, Matrix.mulVec_diagonal]
    have hconj : star (g i) * g i = ((‖g i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, Complex.conj_mul']; norm_cast
    have hstar_real : star (((J i + lam)⁻¹ : ℝ) : ℂ) = (((J i + lam)⁻¹ : ℝ) : ℂ) := by simp
    simp only [Pi.star_apply, Matrix.mulVec_diagonal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, hui, star_mul, hstar_real]
    have halg : (star (g i) * (((J i + lam)⁻¹ : ℝ) : ℂ)) *
        (((J i : ℝ) : ℂ) * ((((J i + lam)⁻¹ : ℝ) : ℂ) * g i)) =
        ((‖g i‖ ^ 2 * J i / (J i + lam) ^ 2 : ℝ) : ℂ) := by
      calc (star (g i) * (((J i + lam)⁻¹ : ℝ) : ℂ)) *
            (((J i : ℝ) : ℂ) * ((((J i + lam)⁻¹ : ℝ) : ℂ) * g i))
          = (star (g i) * g i) * ((J i : ℝ) : ℂ) *
              ((((J i + lam)⁻¹ : ℝ) : ℂ) * (((J i + lam)⁻¹ : ℝ) : ℂ)) := by ring
        _ = ((‖g i‖ ^ 2 : ℝ) : ℂ) * ((J i : ℝ) : ℂ) *
              ((((J i + lam)⁻¹ * (J i + lam)⁻¹ : ℝ)) : ℂ) := by rw [hconj, Complex.ofReal_mul]
        _ = ((‖g i‖ ^ 2 * J i / (J i + lam) ^ 2 : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, div_eq_mul_inv, ← sq, inv_pow]
    rw [halg, Complex.ofReal_re]
  · have hdot : star (G *ᵥ u) ⬝ᵥ m_vec = star u ⬝ᵥ g := by
      calc star (G *ᵥ u) ⬝ᵥ m_vec = (star u ᵥ* Gᴴ) ⬝ᵥ m_vec := by rw [Matrix.star_mulVec]
        _ = star u ⬝ᵥ (Gᴴ *ᵥ m_vec) := (Matrix.dotProduct_mulVec (star u) Gᴴ m_vec).symm
        _ = star u ⬝ᵥ g := by rfl
    rw [hw, hdot, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui : u i = (((J i + lam)⁻¹ : ℝ) : ℂ) * g i := by simp [u, Dinv, Matrix.mulVec_diagonal]
    have hconj : star (g i) * g i = ((‖g i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, Complex.conj_mul']; norm_cast
    have hstar_real : star (((J i + lam)⁻¹ : ℝ) : ℂ) = (((J i + lam)⁻¹ : ℝ) : ℂ) := by simp
    simp only [Pi.star_apply, hui, star_mul, hstar_real]
    have halg : (star (g i) * (((J i + lam)⁻¹ : ℝ) : ℂ)) * g i =
        ((‖g i‖ ^ 2 / (J i + lam) : ℝ) : ℂ) := by
      calc (star (g i) * (((J i + lam)⁻¹ : ℝ) : ℂ)) * g i
          = (star (g i) * g i) * (((J i + lam)⁻¹ : ℝ) : ℂ) := by ring
        _ = ((‖g i‖ ^ 2 : ℝ) : ℂ) * (((J i + lam)⁻¹ : ℝ) : ℂ) := by rw [hconj]
        _ = ((‖g i‖ ^ 2 / (J i + lam) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, div_eq_mul_inv]
    rw [halg, Complex.ofReal_re]

private lemma re_star_dot_smul_one_vec_evd {mt : ℕ} (c : ℝ) (v : Fin mt → ℂ) :
    (star v ⬝ᵥ (((c : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ)) *ᵥ v)).re =
      c * ∑ m : Fin mt, ‖v m‖ ^ 2 := by
  have h1 : ∀ m : Fin mt,
      (star (v m) * (((c : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ)) *ᵥ v) m).re =
        c * ‖v m‖ ^ 2 := by
    intro m
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    have hconj : star (v m) * v m = ((‖v m‖ ^ 2 : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, Complex.conj_mul']; norm_cast
    calc (star (v m) * ((c : ℂ) * v m)).re = ((c : ℂ) * (star (v m) * v m)).re := by ring_nf
      _ = ((c * ‖v m‖ ^ 2 : ℝ) : ℂ).re := by rw [hconj, Complex.ofReal_mul]
      _ = c * ‖v m‖ ^ 2 := Complex.ofReal_re _
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, h1, ← Finset.mul_sum]

/-- **EVD evaluation of `(P3.4)`'s quadratic-linear stream objective (repaired Eq. `(40)`)**:
at `w^* = pliOptimalStreamBeamformer A_W m_vec ϱ ξ`,
`Re(w^{*H} (pliPenaltyGram A_W ϱ) w^*) - 2 Re(w^{*H} m_vec)` equals
`- ∑_i y_i (J_i + (1 + 4ϱξ)/(2ϱ)) / (J_i + (1 + 2ϱξ)/(2ϱ))^2`. -/
theorem pli_quadratic_sub_two_re_eq_evd {mt : ℕ}
    {A_W : Matrix (Fin mt) (Fin mt) ℂ} (hA : A_W.PosSemidef)
    (m_vec : Fin mt → ℂ) {ϱ ξ : ℝ} (hϱ : 0 < ϱ) (hξ : 0 < ξ) :
    let hAh := hA.isHermitian
    let G : Matrix (Fin mt) (Fin mt) ℂ := hAh.eigenvectorUnitary
    let J : Fin mt → ℝ := hAh.eigenvalues
    let wstar := pliOptimalStreamBeamformer A_W m_vec ϱ ξ
    (star wstar ⬝ᵥ (pliPenaltyGram A_W ϱ *ᵥ wstar)).re - 2 * (star wstar ⬝ᵥ m_vec).re =
      - ∑ i : Fin mt,
          ‖(Gᴴ *ᵥ m_vec) i‖ ^ 2 * (J i + (1 + 4 * ϱ * ξ) / (2 * ϱ)) /
            (J i + (1 + 2 * ϱ * ξ) / (2 * ϱ)) ^ 2 := by
  dsimp only
  let hAh := hA.isHermitian
  let G : Matrix (Fin mt) (Fin mt) ℂ := hAh.eigenvectorUnitary
  let J : Fin mt → ℝ := hAh.eigenvalues
  let wstar := pliOptimalStreamBeamformer A_W m_vec ϱ ξ
  have ⟨hquad, hlin⟩ := pli_evd_quad_and_lin hA m_vec hϱ hξ
  have hnorm := pli_norm_sq_optimalStreamBeamformer_eq_evd hA m_vec hϱ hξ
  dsimp only at hquad hlin hnorm
  have hgram : (star wstar ⬝ᵥ (pliPenaltyGram A_W ϱ *ᵥ wstar)).re =
      (1 / (2 * ϱ)) * (∑ m : Fin mt, ‖wstar m‖ ^ 2) + (star wstar ⬝ᵥ (A_W *ᵥ wstar)).re := by
    rw [pliPenaltyGram_def, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
      re_star_dot_smul_one_vec_evd]
  rw [hgram, hnorm, hquad, hlin, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlam : 0 < (1 + 2 * ϱ * ξ) / (2 * ϱ) := by positivity
  have hpos : 0 < J i + (1 + 2 * ϱ * ξ) / (2 * ϱ) :=
    add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hlam
  field_simp [hpos.ne', hϱ.ne']
  ring

/-- **EVD identity for `A_W` without the `(1/(2ϱ)) I` shift (`L487`–`498`)**:
`Re(w^{*H} A_W w^*) - 2 Re(w^{*H} m_vec)` equals
`- ∑_i y_i (J_i + (1 + 2ϱξ)/ϱ) / (J_i + (1 + 2ϱξ)/(2ϱ))^2`. -/
theorem pli_aw_quadratic_sub_two_re_eq_evd {mt : ℕ}
    {A_W : Matrix (Fin mt) (Fin mt) ℂ} (hA : A_W.PosSemidef)
    (m_vec : Fin mt → ℂ) {ϱ ξ : ℝ} (hϱ : 0 < ϱ) (hξ : 0 < ξ) :
    let hAh := hA.isHermitian
    let G : Matrix (Fin mt) (Fin mt) ℂ := hAh.eigenvectorUnitary
    let J : Fin mt → ℝ := hAh.eigenvalues
    let wstar := pliOptimalStreamBeamformer A_W m_vec ϱ ξ
    (star wstar ⬝ᵥ (A_W *ᵥ wstar)).re - 2 * (star wstar ⬝ᵥ m_vec).re =
      - ∑ i : Fin mt,
          ‖(Gᴴ *ᵥ m_vec) i‖ ^ 2 * (J i + (1 + 2 * ϱ * ξ) / ϱ) /
            (J i + (1 + 2 * ϱ * ξ) / (2 * ϱ)) ^ 2 := by
  dsimp only
  have ⟨hquad, hlin⟩ := pli_evd_quad_and_lin hA m_vec hϱ hξ
  rw [hquad, hlin, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlam : 0 < (1 + 2 * ϱ * ξ) / (2 * ϱ) := by positivity
  have hpos : 0 < hA.isHermitian.eigenvalues i + (1 + 2 * ϱ * ξ) / (2 * ϱ) :=
    add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hlam
  field_simp [hpos.ne', hϱ.ne']
  ring

/-- Repaired stream contribution `E_{j,k}` in Eq. `(41)`:
`- ∑_{i=1}^{M_t} y_{i,j,k} (J^{[i,i]} + (1 + 4ϱξ)/(2ϱ)) / (J^{[i,i]} + (1 + 2ϱξ)/(2ϱ))^2`. -/
@[nolint defsWithUnderscore]
def pliStreamContribution {mt : ℕ} (J : Fin mt → ℝ) (y : Fin mt → ℝ) (ϱ ξ : ℝ) : ℝ :=
  - ∑ i : Fin mt,
      y i * (J i + (1 + 4 * ϱ * ξ) / (2 * ϱ)) / (J i + (1 + 2 * ϱ * ξ) / (2 * ϱ)) ^ 2

theorem pliStreamContribution_def {mt : ℕ} (J : Fin mt → ℝ) (y : Fin mt → ℝ) (ϱ ξ : ℝ) :
    pliStreamContribution J y ϱ ξ =
      - ∑ i : Fin mt,
          y i * (J i + (1 + 4 * ϱ * ξ) / (2 * ϱ)) /
            (J i + (1 + 2 * ϱ * ξ) / (2 * ϱ)) ^ 2 := by rfl

/-- When `0 < ϱ`, `0 < ξ`, `0 ≤ J i`, and `0 ≤ y i`, `pliStreamContribution J y ϱ ξ ≤ 0`. -/
theorem pliStreamContribution_nonpos {mt : ℕ} {J y : Fin mt → ℝ} {ϱ ξ : ℝ}
    (hϱ : 0 < ϱ) (hξ : 0 < ξ) (hJ : ∀ i : Fin mt, 0 ≤ J i) (hy : ∀ i : Fin mt, 0 ≤ y i) :
    pliStreamContribution J y ϱ ξ ≤ 0 := by
  rw [pliStreamContribution_def, neg_nonpos]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hJi := hJ i
  have hyi := hy i
  positivity

/-- Closed-form binary data-stream selection rule `T_k^{[j,j]}` in Eq. `(41)`:
activates stream `(j, k)` (`1`) iff `β μ E_{j,k} + (1 - β)(P_{RF} + 2 M_t P_A) < 0`. -/
@[nolint defsWithUnderscore]
def pliOptimalStreamSelection (mt : ℕ) (β μ pRF pA E : ℝ) : Fin 2 :=
  if β * μ * E + (1 - β) * (pRF + 2 * (mt : ℝ) * pA) < 0 then 1 else 0

theorem pliOptimalStreamSelection_def (mt : ℕ) (β μ pRF pA E : ℝ) :
    pliOptimalStreamSelection mt β μ pRF pA E =
      if β * μ * E + (1 - β) * (pRF + 2 * (mt : ℝ) * pA) < 0 then 1 else 0 := by rfl

/-- **Pointwise stream-selection optimality (Eq. `(41)`)**: `pliOptimalStreamSelection` minimizes
`t ↦ t * (β μ E + (1 - β)(P_{RF} + 2 M_t P_A))` over `t ∈ {0, 1}`. -/
theorem pliOptimalStreamSelection_minimizes (mt : ℕ) (β μ pRF pA E : ℝ) (t : Fin 2) :
    ((pliOptimalStreamSelection mt β μ pRF pA E : ℕ) : ℝ) *
        (β * μ * E + (1 - β) * (pRF + 2 * (mt : ℝ) * pA)) ≤
      ((t : ℕ) : ℝ) * (β * μ * E + (1 - β) * (pRF + 2 * (mt : ℝ) * pA)) := by
  rw [pliOptimalStreamSelection_def]
  split_ifs with hlt <;> fin_cases t <;> simp <;> linarith

private lemma mul_binaryDiagMatrix_entry_sel {mt mr : ℕ} (W : Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin mr → Fin 2) (m : Fin mt) (j : Fin mr) :
    (W * binaryDiagMatrix sel) m j = W m j * ((sel j : ℕ) : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [binaryDiagMatrix_apply_same]
  · intro c _ hcj; rw [binaryDiagMatrix_apply_ne sel hcj, mul_zero]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- **Joint optimality of `(w̄^*(ξ), T^*(ξ))` for subproblem `(P3.4)` (Eqs. `(38a)`–`(41)`)**:
for `0 < ϱ`, `0 < ξ`, `0 ≤ β`, `0 ≤ μ`, and `Γ_k ⪰ 0`:
1. `sel^*` minimizes `pliSubproblemP34Obj` at `W^*` over all `sel`, and
2. `W^*` minimizes the `(P3.4)` Lagrangian at `sel^*` over all `Wbar`. -/
theorem pliJointStreamwiseLagrangian_optimal {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (hΓ : ∀ k : Fin K, (Γ k).PosSemidef)
    (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    {μ β pRF pA ϱ ξ : ℝ} (hϱ : 0 < ϱ) (hξ : 0 < ξ) (hβ : 0 ≤ β) (hμ : 0 ≤ μ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2) :
    let A_W := ∑ i : Fin K, (H i)ᴴ * Z i * Γ i * (Z i)ᴴ * H i
    let hA : A_W.PosSemidef := by
      refine Finset.sum_induction _ (fun M : Matrix (Fin mt) (Fin mt) ℂ ↦ M.PosSemidef)
        (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ ?_
      have hterm : ((Z i)ᴴ * H i)ᴴ * Γ i * ((Z i)ᴴ * H i) =
          (H i)ᴴ * Z i * Γ i * (Z i)ᴴ * H i := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← hterm]
      exact (hΓ i).conjTranspose_mul_mul_same ((Z i)ᴴ * H i)
    let G : Matrix (Fin mt) (Fin mt) ℂ := hA.isHermitian.eigenvectorUnitary
    let J : Fin mt → ℝ := hA.isHermitian.eigenvalues
    let Wstar : Fin K → Matrix (Fin mt) (Fin mr) ℂ := fun k ↦
      Matrix.of fun m j ↦ pliOptimalStreamBeamformer A_W (pliMatchedVec H Z Γ P W ϱ k j) ϱ ξ m
    let selStar : Fin K → Fin mr → Fin 2 := fun k j ↦
      pliOptimalStreamSelection mt β μ pRF pA
        (pliStreamContribution J
          (fun i ↦ ‖(Gᴴ *ᵥ pliMatchedVec H Z Γ P W ϱ k j) i‖ ^ 2) ϱ ξ)
    pliSubproblemP34Obj H Wstar Γ Z selStar P W μ β pRF pA ϱ ≤
        pliSubproblemP34Obj H Wstar Γ Z sel P W μ β pRF pA ϱ ∧
      pliSubproblemP34Obj H Wstar Γ Z selStar P W μ β pRF pA ϱ +
          β * μ * ξ * totalTransmitPower (fun k ↦ Wstar k * binaryDiagMatrix (selStar k)) ≤
        pliSubproblemP34Obj H Wbar Γ Z selStar P W μ β pRF pA ϱ +
          β * μ * ξ * totalTransmitPower (fun k ↦ Wbar k * binaryDiagMatrix (selStar k)) := by
  dsimp only
  let A_W := ∑ i : Fin K, (H i)ᴴ * Z i * Γ i * (Z i)ᴴ * H i
  have hA : A_W.PosSemidef := by
    refine Finset.sum_induction _ (fun M : Matrix (Fin mt) (Fin mt) ℂ ↦ M.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ ?_
    have hterm : ((Z i)ᴴ * H i)ᴴ * Γ i * ((Z i)ᴴ * H i) =
        (H i)ᴴ * Z i * Γ i * (Z i)ᴴ * H i := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← hterm]
    exact (hΓ i).conjTranspose_mul_mul_same ((Z i)ᴴ * H i)
  let G : Matrix (Fin mt) (Fin mt) ℂ := hA.isHermitian.eigenvectorUnitary
  let J : Fin mt → ℝ := hA.isHermitian.eigenvalues
  let Wstar : Fin K → Matrix (Fin mt) (Fin mr) ℂ := fun k ↦
    Matrix.of fun m j ↦ pliOptimalStreamBeamformer A_W (pliMatchedVec H Z Γ P W ϱ k j) ϱ ξ m
  let selStar : Fin K → Fin mr → Fin 2 := fun k j ↦
    pliOptimalStreamSelection mt β μ pRF pA
      (pliStreamContribution J
        (fun i ↦ ‖(Gᴴ *ᵥ pliMatchedVec H Z Γ P W ϱ k j) i‖ ^ 2) ϱ ξ)
  have hWstar_eval : ∀ k j,
      (star (fun m ↦ Wstar k m j) ⬝ᵥ (pliPenaltyGram A_W ϱ *ᵥ (fun m ↦ Wstar k m j))).re -
        2 * (star (fun m ↦ Wstar k m j) ⬝ᵥ pliMatchedVec H Z Γ P W ϱ k j).re =
        pliStreamContribution J
          (fun i ↦ ‖(Gᴴ *ᵥ pliMatchedVec H Z Γ P W ϱ k j) i‖ ^ 2) ϱ ξ := by
    intro k j
    rw [pliStreamContribution_def]
    exact pli_quadratic_sub_two_re_eq_evd hA (pliMatchedVec H Z Γ P W ϱ k j) hϱ hξ
  constructor
  · rw [pliSubproblemP34Obj_def, pliSubproblemP34Obj_def]
    dsimp only
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hk := hWstar_eval k j
    dsimp only [Wstar] at hk ⊢
    rw [hk]
    exact pliOptimalStreamSelection_minimizes mt β μ pRF pA _ (sel k j)
  · have hpow_stream : ∀ W' : Fin K → Matrix (Fin mt) (Fin mr) ℂ,
        totalTransmitPower (fun k ↦ W' k * binaryDiagMatrix (selStar k)) =
          ∑ k : Fin K, ∑ j : Fin mr,
            ((selStar k j : ℕ) : ℝ) * (∑ m : Fin mt, ‖W' k m j‖ ^ 2) := by
      intro W'
      rw [totalTransmitPower_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      simp only [Complex.normSq_eq_norm_sq, mul_binaryDiagMatrix_entry_sel]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      generalize hx : selStar k j = x
      fin_cases x <;> simp
    have hrearr : ∀ W' : Fin K → Matrix (Fin mt) (Fin mr) ℂ,
        pliSubproblemP34Obj H W' Γ Z selStar P W μ β pRF pA ϱ +
          β * μ * ξ * totalTransmitPower (fun k ↦ W' k * binaryDiagMatrix (selStar k)) =
        ∑ k : Fin K, ∑ j : Fin mr, ((selStar k j : ℕ) : ℝ) *
          (β * μ *
            ((star (fun m ↦ W' k m j) ⬝ᵥ
                (pliPenaltyGram A_W ϱ *ᵥ (fun m ↦ W' k m j))).re -
              2 * (star (fun m ↦ W' k m j) ⬝ᵥ pliMatchedVec H Z Γ P W ϱ k j).re +
              ξ * (∑ m : Fin mt, ‖W' k m j‖ ^ 2)) +
            (1 - β) * (pRF + 2 * (mt : ℝ) * pA)) := by
      intro W'
      rw [pliSubproblemP34Obj_def, hpow_stream W']
      dsimp only [A_W]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [← Finset.mul_sum]
      ring
    rw [hrearr Wstar, hrearr Wbar]
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hlag :
        (star (fun m ↦ Wstar k m j) ⬝ᵥ
            (pliPenaltyGram A_W ϱ *ᵥ (fun m ↦ Wstar k m j))).re -
          2 * (star (fun m ↦ Wstar k m j) ⬝ᵥ pliMatchedVec H Z Γ P W ϱ k j).re +
          ξ * (∑ m : Fin mt, ‖Wstar k m j‖ ^ 2) ≤
        (star (fun m ↦ Wbar k m j) ⬝ᵥ
            (pliPenaltyGram A_W ϱ *ᵥ (fun m ↦ Wbar k m j))).re -
          2 * (star (fun m ↦ Wbar k m j) ⬝ᵥ pliMatchedVec H Z Γ P W ϱ k j).re +
          ξ * (∑ m : Fin mt, ‖Wbar k m j‖ ^ 2) :=
      pliStreamLagrangian_optimalStreamBeamformer_le hA
        (pliMatchedVec H Z Γ P W ϱ k j) hϱ hξ (fun m ↦ Wbar k m j)
    have hβμ : 0 ≤ β * μ := mul_nonneg hβ hμ
    linarith [mul_le_mul_of_nonneg_left hlag hβμ]

end PliEVDAndSelection

/-! ### 2. PLI Bisection Transmit-Power Sum and Monotonicity (Eq. `(42)`) -/

section PliBisectionPower

/-- Total transmit power `P_{PLI}(ξ)` at `(w̄^*(ξ), T^*(ξ))` evaluated via Eq. `(42)`. -/
@[nolint defsWithUnderscore]
def pliBisectionPowerSum {K mr mt : ℕ} (J : Fin mt → ℝ)
    (y : Fin K → Fin mr → Fin mt → ℝ) (β μ pRF pA ϱ ξ : ℝ) : ℝ :=
  ∑ k : Fin K, ∑ j : Fin mr,
    ((pliOptimalStreamSelection mt β μ pRF pA (pliStreamContribution J (y k j) ϱ ξ) : ℕ) : ℝ) *
      (∑ i : Fin mt, y k j i / (J i + (1 + 2 * ϱ * ξ) / (2 * ϱ)) ^ 2)

theorem pliBisectionPowerSum_def {K mr mt : ℕ} (J : Fin mt → ℝ)
    (y : Fin K → Fin mr → Fin mt → ℝ) (β μ pRF pA ϱ ξ : ℝ) :
    pliBisectionPowerSum J y β μ pRF pA ϱ ξ =
      ∑ k : Fin K, ∑ j : Fin mr,
        ((pliOptimalStreamSelection mt β μ pRF pA
            (pliStreamContribution J (y k j) ϱ ξ) : ℕ) : ℝ) *
          (∑ i : Fin mt, y k j i / (J i + (1 + 2 * ϱ * ξ) / (2 * ϱ)) ^ 2) := by rfl

private lemma pliStreamContribution_monotone {mt : ℕ} {J y : Fin mt → ℝ}
    (hJ : ∀ i : Fin mt, 0 ≤ J i) (hy : ∀ i : Fin mt, 0 ≤ y i)
    {ϱ ξ₁ ξ₂ : ℝ} (hϱ : 0 < ϱ) (hξ₁ : 0 < ξ₁) (hle : ξ₁ ≤ ξ₂) :
    pliStreamContribution J y ϱ ξ₁ ≤ pliStreamContribution J y ϱ ξ₂ := by
  rw [pliStreamContribution_def, pliStreamContribution_def, neg_le_neg_iff]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hJi := hJ i
  have hyi := hy i
  have hξ₂ : 0 < ξ₂ := lt_of_lt_of_le hξ₁ hle
  set s : ℝ := J i + 1 / (2 * ϱ)
  have hs : 0 < s := by positivity
  have hid₁ : J i + (1 + 4 * ϱ * ξ₁) / (2 * ϱ) = s + 2 * ξ₁ := by
    dsimp only [s]; field_simp [hϱ.ne']; ring
  have hid₂ : J i + (1 + 4 * ϱ * ξ₂) / (2 * ϱ) = s + 2 * ξ₂ := by
    dsimp only [s]; field_simp [hϱ.ne']; ring
  have hden₁ : J i + (1 + 2 * ϱ * ξ₁) / (2 * ϱ) = s + ξ₁ := by
    dsimp only [s]; field_simp [hϱ.ne']; ring
  have hden₂ : J i + (1 + 2 * ϱ * ξ₂) / (2 * ϱ) = s + ξ₂ := by
    dsimp only [s]; field_simp [hϱ.ne']; ring
  rw [hid₁, hid₂, hden₁, hden₂, mul_div_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hyi
  have hd₁ : 0 < s + ξ₁ := add_pos hs hξ₁
  have hd₂ : 0 < s + ξ₂ := add_pos hs hξ₂
  rw [div_le_div_iff₀ (sq_pos_of_pos hd₂) (sq_pos_of_pos hd₁)]
  have hdiff : (s + 2 * ξ₁) * (s + ξ₂) ^ 2 - (s + 2 * ξ₂) * (s + ξ₁) ^ 2 =
      (ξ₂ - ξ₁) * (s * (ξ₂ + ξ₁) + 2 * ξ₁ * ξ₂) := by ring
  have hnonneg : 0 ≤ (ξ₂ - ξ₁) * (s * (ξ₂ + ξ₁) + 2 * ξ₁ * ξ₂) := by
    have h1 : 0 ≤ ξ₂ - ξ₁ := sub_nonneg.mpr hle
    positivity
  linarith

private lemma pliOptimalStreamSelection_antitone (mt : ℕ) {β μ : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (pRF pA : ℝ) {E₁ E₂ : ℝ} (hE : E₁ ≤ E₂) :
    ((pliOptimalStreamSelection mt β μ pRF pA E₂ : ℕ) : ℝ) ≤
      ((pliOptimalStreamSelection mt β μ pRF pA E₁ : ℕ) : ℝ) := by
  have hmul : β * μ * E₁ ≤ β * μ * E₂ := mul_le_mul_of_nonneg_left hE (mul_nonneg hβ hμ)
  rw [pliOptimalStreamSelection_def, pliOptimalStreamSelection_def]
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exfalso; apply h1; linarith
  · norm_num
  · exact le_rfl

/-- **Monotonicity of PLI Bisection transmit power (Eq. `(42)`)**: for `0 < ϱ`, `0 < ξ₁ ≤ ξ₂`,
`0 ≤ β`, `0 ≤ μ`, `0 ≤ J i`, and `0 ≤ y k j i`, `P_{PLI}(ξ₂) ≤ P_{PLI}(ξ₁)`. -/
theorem pliBisectionPowerSum_antitone {K mr mt : ℕ} {J : Fin mt → ℝ}
    {y : Fin K → Fin mr → Fin mt → ℝ} {β μ ϱ : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hϱ : 0 < ϱ) (hJ : ∀ i : Fin mt, 0 ≤ J i)
    (hy : ∀ k : Fin K, ∀ j : Fin mr, ∀ i : Fin mt, 0 ≤ y k j i)
    (pRF pA : ℝ) {ξ₁ ξ₂ : ℝ} (hξ₁ : 0 < ξ₁) (hle : ξ₁ ≤ ξ₂) :
    pliBisectionPowerSum J y β μ pRF pA ϱ ξ₂ ≤
      pliBisectionPowerSum J y β μ pRF pA ϱ ξ₁ := by
  rw [pliBisectionPowerSum_def, pliBisectionPowerSum_def]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hE : pliStreamContribution J (y k j) ϱ ξ₁ ≤
      pliStreamContribution J (y k j) ϱ ξ₂ :=
    pliStreamContribution_monotone hJ (hy k j) hϱ hξ₁ hle
  have ht_le :
      ((pliOptimalStreamSelection mt β μ pRF pA
          (pliStreamContribution J (y k j) ϱ ξ₂) : ℕ) : ℝ) ≤
        ((pliOptimalStreamSelection mt β μ pRF pA
          (pliStreamContribution J (y k j) ϱ ξ₁) : ℕ) : ℝ) :=
    pliOptimalStreamSelection_antitone mt hβ hμ pRF pA hE
  have hs_le : (∑ i : Fin mt, y k j i / (J i + (1 + 2 * ϱ * ξ₂) / (2 * ϱ)) ^ 2) ≤
      (∑ i : Fin mt, y k j i / (J i + (1 + 2 * ϱ * ξ₁) / (2 * ϱ)) ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hJi := hJ i
    have hyijk := hy k j i
    have hξ₂ : 0 < ξ₂ := lt_of_lt_of_le hξ₁ hle
    have hlam₁ : (1 + 2 * ϱ * ξ₁) / (2 * ϱ) ≤ (1 + 2 * ϱ * ξ₂) / (2 * ϱ) := by
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      nlinarith
    have hd₁ : 0 < J i + (1 + 2 * ϱ * ξ₁) / (2 * ϱ) := by positivity
    have hd₂ : 0 < J i + (1 + 2 * ϱ * ξ₂) / (2 * ϱ) := by positivity
    have hsq : (J i + (1 + 2 * ϱ * ξ₁) / (2 * ϱ)) ^ 2 ≤
        (J i + (1 + 2 * ϱ * ξ₂) / (2 * ϱ)) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left hyijk (sq_pos_of_pos hd₁) hsq
  have hs_nonneg : 0 ≤ ∑ i : Fin mt, y k j i / (J i + (1 + 2 * ϱ * ξ₂) / (2 * ϱ)) ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hJi := hJ i
    have hyijk := hy k j i
    have hξ₂ : 0 < ξ₂ := lt_of_lt_of_le hξ₁ hle
    positivity
  exact mul_le_mul ht_le hs_le hs_nonneg (Nat.cast_nonneg _)

end PliBisectionPower

end Papers.arxiv_2312_15757
