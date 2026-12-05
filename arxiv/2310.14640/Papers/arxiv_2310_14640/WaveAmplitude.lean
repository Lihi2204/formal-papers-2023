module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastien Galtier, "A multiple time scale
   approach for anisotropic inertial wave turbulence", arXiv:2310.14640 (v1),
   https://arxiv.org/abs/2310.14640v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2310_14640.CanonicalVariables

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Anisotropic Nonlinear Wave Amplitude Equation and Coupling Symmetries

This module formalizes Section 2.3 of Sébastien Galtier,
"A multiple time scale approach for anisotropic inertial wave turbulence" (`arXiv:2310.14640v1`):

- Exact toroidal-poloidal expansion of the Fourier-space advection and vortex-stretching
  integrands `i (wHat_p · q) uHat_q` and `i (uHat_p · q) wHat_q` (equations (13) and (15)),
  together with their anisotropic limits (`k_⊥ ≫ k_∥`, equations (14) and (16)).
- Combined nonlinear term `NL_k` in the anisotropic limit (equation (17)) and the exact `O(k_∥)`
  difference between the two anisotropic terms when `k_∥ ≠ 0`.
- Anisotropic canonical variable reconstruction `ψHat_k = -(1 / (2 k_⊥)) ∑_s s A_k^s` and
  `φHat_k = (1 / (2 k_⊥²)) ∑_s A_k^s` (equations (18a)–(18b)), canonical substitution
  (equation (19)), and `(p, s_p) ↔ (q, s_q)` symmetrization (equation (20)).
- Anisotropic Coriolis projection (equations (21)–(22b)), canonical nonlinear evolution
  (equations (23)–(25)), interaction representation `A_k^s = ε a_k^s exp(-i s ω_k t)`
  (equation (26)), and the anisotropic wave amplitude equation (equations (27)–(28)).
- All six algebraic and resonance symmetries of `L_{kpq}^{s s_p s_q}` (equations (29a)–(29f),
  including the corrected sign in equation (29c) and explicit counterexample to the printed sign),
  plus vanishing for collinear perpendicular wavevectors and equal perpendicular wavenumbers
  with identical polarities.

## Main declarations

- `Papers.arxiv_2310_14640.complexDot`: complex-real inner product `∑ i, u i * (q i : ℂ)`.
- `Papers.arxiv_2310_14640.nonlinearTerm1Integrand`,
  `Papers.arxiv_2310_14640.nonlinearTerm2Integrand`,
  `Papers.arxiv_2310_14640.nonlinearTerm1Anisotropic`,
  `Papers.arxiv_2310_14640.nonlinearTerm2Anisotropic`,
  `Papers.arxiv_2310_14640.nonlinearCombinedAnisotropic`: nonlinear integrands (Eqs. 13–17).
- `Papers.arxiv_2310_14640.anisoPsiHat`, `Papers.arxiv_2310_14640.anisoPhiHat`,
  `Papers.arxiv_2310_14640.nonlinearCombinedAnisotropic_canonical`,
  `Papers.arxiv_2310_14640.nonlinearCombinedAnisotropic_symm`: canonical reconstruction and
  symmetrization (Eqs. 18–20).
- `Papers.arxiv_2310_14640.anisoCoriolisProjection`,
  `Papers.arxiv_2310_14640.canonicalVar_aniso_nonlinear_rhs`,
  `Papers.arxiv_2310_14640.interactionAmplitude`, `Papers.arxiv_2310_14640.freqMismatch`,
  `Papers.arxiv_2310_14640.couplingCoeff`, `Papers.arxiv_2310_14640.waveAmplitude_integrand_eq`:
  Coriolis projection, interaction amplitude, and wave amplitude equation (Eqs. 21–28).
- `Papers.arxiv_2310_14640.couplingCoeff_zero_left`,
  `Papers.arxiv_2310_14640.couplingCoeff_swap_pq`,
  `Papers.arxiv_2310_14640.couplingCoeff_swap_kp_of_resonantTriad`,
  `Papers.arxiv_2310_14640.couplingCoeff_cyclic_conv`,
  `Papers.arxiv_2310_14640.counterexample_eq29c_sign`,
  `Papers.arxiv_2310_14640.couplingCoeff_neg_pol`,
  `Papers.arxiv_2310_14640.couplingCoeff_neg_k`,
  `Papers.arxiv_2310_14640.couplingCoeff_neg_all`,
  `Papers.arxiv_2310_14640.couplingCoeff_eq_zero_of_collinear`,
  `Papers.arxiv_2310_14640.couplingCoeff_eq_zero_of_eq_kPerp_eq_pol`: coupling symmetries and
  vanishing laws (Eqs. 29a–29f).

## Source correspondence

- `arxiv-v1.tex` lines 151–215: equations (13)–(20) (nonlinear terms, canonical variables, and
  symmetrization).
- `arxiv-v1.tex` lines 216–273: equations (21)–(29f) (Coriolis projection, wave amplitude
  equation, coupling symmetries, and vanishing properties).

## Formalization Notes

- Equation (29c) (`arxiv-v1.tex:264`) prints
  `L_{pkq}^{s_p s s_q} = -(s_p ω_p / (s ω_k)) L_{kpq}^{s s_p s_q}`.
  Under the three-wave resonance condition `k + p + q = 0` and `s ω_k + s_p ω_p + s_q ω_q = 0`
  (or `k = p + q` with `s ω_k - s_p ω_p - s_q ω_q = 0`), the sign flip from
  `k_⊥ × q_⊥ = -(p_⊥ × q_⊥)` cancels the sign flip from the resonance ratio identity
  `(s_q q_⊥ - s k_⊥) / (s_p ω_p) = -(s_q q_⊥ - s_p p_⊥) / (s ω_k)`, yielding
  `L_{pkq}^{s_p s s_q} = +(s_p ω_p / (s ω_k)) L_{kpq}^{s s_p s_q}` (proved in
  `couplingCoeff_swap_kp_of_resonantTriad`). The minus sign holds instead for the cyclic-negated
  permutation `L_{p,-q,k}^{s_p s_q s} = -(s_p ω_p / (s ω_k)) L_{kpq}^{s s_p s_q}` on
  `k = p + q` (`couplingCoeff_cyclic_conv`), which is the identity actually used in Section 3.2.
-/

@[expose] public section

namespace Papers.arxiv_2310_14640

open scoped Matrix

private theorem toReal_pow_three (s : Polarity) : s.toReal ^ 3 = s.toReal := by
  cases s <;> norm_num

private theorem toReal_pow_four (s : Polarity) : s.toReal ^ 4 = 1 := by
  cases s <;> norm_num

private theorem ofReal_toReal_sq (s : Polarity) : (s.toReal : ℂ) ^ 2 = 1 := by
  exact_mod_cast s.toReal_sq

private theorem ofReal_toReal_pow_three (s : Polarity) :
    (s.toReal : ℂ) ^ 3 = (s.toReal : ℂ) := by
  exact_mod_cast toReal_pow_three s

private theorem complex_I_pow_three : Complex.I ^ 3 = -Complex.I := by
  calc
    Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
    _ = -Complex.I := by rw [Complex.I_sq]; ring

private theorem fourierVelocity_def' (ePar k : Fin 3 → ℝ) (ψHat φHat : ℂ) :
    fourierVelocity ePar k ψHat φHat =
      fun i ↦ Complex.I * ψHat * ((k ⨯₃ ePar) i : ℂ) + φHat * (poloidalBasis ePar k i : ℂ) := rfl

private theorem fourierVorticity_def' (ePar k : Fin 3 → ℝ) (ψHat φHat : ℂ) :
    fourierVorticity ePar k ψHat φHat =
      fun i ↦ ψHat * (poloidalBasis ePar k i : ℂ) +
        Complex.I * (waveNumberSq k : ℂ) * φHat * ((k ⨯₃ ePar) i : ℂ) := rfl

/-! ### Exact and anisotropic nonlinear integrands (Eqs. 13–17) -/

/-- Complex-real inner product `u · q = ∑ᵢ uᵢ qᵢ` for `u : ℂ³` and `q : ℝ³`. -/
def complexDot (u : Fin 3 → ℂ) (q : Fin 3 → ℝ) : ℂ :=
  ∑ i : Fin 3, u i * (q i : ℂ)

theorem complexDot_def (u : Fin 3 → ℂ) (q : Fin 3 → ℝ) :
    complexDot u q = ∑ i : Fin 3, u i * (q i : ℂ) := rfl

private theorem poloidalBasis_dot_eq (ePar p q : Fin 3 → ℝ) :
    poloidalBasis ePar p ⬝ᵥ q = waveNumberSq p * kPar ePar q - kPar ePar p * (p ⬝ᵥ q) := by
  rw [poloidalBasis_def, kPar_def, kPar_def]
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm ePar q]

/-- First nonlinear integrand `i (wHat_p · q) uHat_q` expanded in the toroidal-poloidal basis
(`arxiv-v1.tex:154-158`, equation (13)). -/
def nonlinearTerm1Integrand (ePar p q : Fin 3 → ℝ) (ψp φp ψq φq : ℂ) : Fin 3 → ℂ :=
  let qpCross : ℂ := ((q ⬝ᵥ (p ⨯₃ ePar) : ℝ) : ℂ)
  let pqDiff : ℂ := ((kPar ePar p * (p ⬝ᵥ q) - waveNumberSq p * kPar ePar q : ℝ) : ℂ)
  let polQ : Fin 3 → ℂ := fun i ↦ (poloidalBasis ePar q i : ℂ)
  let torQ : Fin 3 → ℂ := fun i ↦ ((q ⨯₃ ePar) i : ℂ)
  Complex.I •
    ((Complex.I * φp * φq * (waveNumberSq p : ℂ) * qpCross) • polQ -
      (φp * ψq * (waveNumberSq p : ℂ) * qpCross) • torQ -
      (ψp * φq * pqDiff) • polQ -
      (Complex.I * ψp * ψq * pqDiff) • torQ)

/-- Equivalence between `i (wHat_p · q) uHat_q` and the expanded toroidal-poloidal form of
equation (13) (`arxiv-v1.tex:154-158`). -/
theorem nonlinearTerm1Integrand_eq_dot_smul (ePar p q : Fin 3 → ℝ) (ψp φp ψq φq : ℂ) :
    Complex.I •
        (complexDot (fourierVorticity ePar p ψp φp) q • fourierVelocity ePar q ψq φq) =
      nonlinearTerm1Integrand ePar p q ψp φp ψq φq := by
  have h1 : (∑ i : Fin 3, (poloidalBasis ePar p i : ℂ) * (q i : ℂ)) =
      ((waveNumberSq p * kPar ePar q - kPar ePar p * (p ⬝ᵥ q) : ℝ) : ℂ) := by
    have hd := poloidalBasis_dot_eq ePar p q
    simp only [dotProduct, Fin.sum_univ_three] at hd ⊢; exact_mod_cast hd
  have h2 : (∑ i : Fin 3, ((p ⨯₃ ePar) i : ℂ) * (q i : ℂ)) = ((q ⬝ᵥ (p ⨯₃ ePar) : ℝ) : ℂ) := by
    have hd : (p ⨯₃ ePar) ⬝ᵥ q = q ⬝ᵥ (p ⨯₃ ePar) := dotProduct_comm _ _
    simp only [dotProduct, Fin.sum_univ_three] at hd ⊢; exact_mod_cast hd
  have hdot : complexDot (fourierVorticity ePar p ψp φp) q =
      Complex.I * (waveNumberSq p : ℂ) * φp * ((q ⬝ᵥ (p ⨯₃ ePar) : ℝ) : ℂ) -
        ψp * ((kPar ePar p * (p ⬝ᵥ q) - waveNumberSq p * kPar ePar q : ℝ) : ℂ) := by
    rw [complexDot_def, fourierVorticity_def']
    simp only [Fin.sum_univ_three] at h1 h2 ⊢
    push_cast at h1 ⊢
    linear_combination ψp * h1 + Complex.I * (waveNumberSq p : ℂ) * φp * h2
  ext i
  rw [fourierVelocity_def']
  simp only [nonlinearTerm1Integrand, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [hdot]; push_cast; ring_nf; simp only [Complex.I_sq, complex_I_pow_three]; ring

/-- Anisotropic limit (`k_⊥ ≫ k_∥`) of the first nonlinear integrand (`arxiv-v1.tex:162-166`,
equation (14)). -/
noncomputable def nonlinearTerm1Anisotropic (ePar p q : Fin 3 → ℝ) (ψp φp ψq φq : ℂ) :
    Fin 3 → ℂ :=
  let qpTriple : ℂ := ((ePar ⬝ᵥ (kPerpVec ePar q ⨯₃ kPerpVec ePar p) : ℝ) : ℂ)
  let pqPerpDiff : ℂ :=
    ((kPar ePar p * (kPerpVec ePar p ⬝ᵥ kPerpVec ePar q) -
      kPerp ePar p ^ 2 * kPar ePar q : ℝ) : ℂ)
  let eParC : Fin 3 → ℂ := fun i ↦ (ePar i : ℂ)
  let torQPerp : Fin 3 → ℂ := fun i ↦ ((kPerpVec ePar q ⨯₃ ePar) i : ℂ)
  Complex.I •
    ((Complex.I * φp * φq * (kPerp ePar p ^ 2 : ℂ) * (kPerp ePar q ^ 2 : ℂ) * qpTriple) •
        eParC -
      (φp * ψq * (kPerp ePar p ^ 2 : ℂ) * qpTriple) • torQPerp -
      (ψp * φq * (kPerp ePar q ^ 2 : ℂ) * pqPerpDiff) • eParC -
      (Complex.I * ψp * ψq * pqPerpDiff) • torQPerp)

/-- Second nonlinear integrand `i (uHat_p · q) wHat_q` expanded in the toroidal-poloidal basis
(`arxiv-v1.tex:172-176`, equation (15)). -/
def nonlinearTerm2Integrand (ePar p q : Fin 3 → ℝ) (ψp φp ψq φq : ℂ) : Fin 3 → ℂ :=
  let qpCross : ℂ := ((q ⬝ᵥ (p ⨯₃ ePar) : ℝ) : ℂ)
  let pqDiff : ℂ := ((waveNumberSq p * kPar ePar q - kPar ePar p * (p ⬝ᵥ q) : ℝ) : ℂ)
  let polQ : Fin 3 → ℂ := fun i ↦ (poloidalBasis ePar q i : ℂ)
  let torQ : Fin 3 → ℂ := fun i ↦ ((q ⨯₃ ePar) i : ℂ)
  Complex.I •
    ((Complex.I * φp * φq * pqDiff * (waveNumberSq q : ℂ)) • torQ +
      (φp * ψq * pqDiff) • polQ -
      (ψp * φq * qpCross * (waveNumberSq q : ℂ)) • torQ +
      (Complex.I * ψp * ψq * qpCross) • polQ)

/-- Equivalence between `i (uHat_p · q) wHat_q` and the expanded toroidal-poloidal form of
equation (15) (`arxiv-v1.tex:172-176`). -/
theorem nonlinearTerm2Integrand_eq_dot_smul (ePar p q : Fin 3 → ℝ) (ψp φp ψq φq : ℂ) :
    Complex.I •
        (complexDot (fourierVelocity ePar p ψp φp) q • fourierVorticity ePar q ψq φq) =
      nonlinearTerm2Integrand ePar p q ψp φp ψq φq := by
  have h1 : (∑ i : Fin 3, (poloidalBasis ePar p i : ℂ) * (q i : ℂ)) =
      ((waveNumberSq p * kPar ePar q - kPar ePar p * (p ⬝ᵥ q) : ℝ) : ℂ) := by
    have hd := poloidalBasis_dot_eq ePar p q
    simp only [dotProduct, Fin.sum_univ_three] at hd ⊢; exact_mod_cast hd
  have h2 : (∑ i : Fin 3, ((p ⨯₃ ePar) i : ℂ) * (q i : ℂ)) = ((q ⬝ᵥ (p ⨯₃ ePar) : ℝ) : ℂ) := by
    have hd : (p ⨯₃ ePar) ⬝ᵥ q = q ⬝ᵥ (p ⨯₃ ePar) := dotProduct_comm _ _
    simp only [dotProduct, Fin.sum_univ_three] at hd ⊢; exact_mod_cast hd
  have hdot : complexDot (fourierVelocity ePar p ψp φp) q =
      Complex.I * ψp * ((q ⬝ᵥ (p ⨯₃ ePar) : ℝ) : ℂ) +
        φp * ((waveNumberSq p * kPar ePar q - kPar ePar p * (p ⬝ᵥ q) : ℝ) : ℂ) := by
    rw [complexDot_def, fourierVelocity_def']
    simp only [Fin.sum_univ_three] at h1 h2 ⊢
    linear_combination Complex.I * ψp * h2 + φp * h1
  ext i
  rw [fourierVorticity_def']
  simp only [nonlinearTerm2Integrand, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  rw [hdot]; ring_nf; simp only [Complex.I_sq, complex_I_pow_three]; ring

/-- Anisotropic limit (`k_⊥ ≫ k_∥`) of the second nonlinear integrand (`arxiv-v1.tex:180-184`,
equation (16)). -/
noncomputable def nonlinearTerm2Anisotropic (ePar p q : Fin 3 → ℝ) (ψp φp ψq φq : ℂ) :
    Fin 3 → ℂ :=
  let qpTriple : ℂ := ((ePar ⬝ᵥ (kPerpVec ePar q ⨯₃ kPerpVec ePar p) : ℝ) : ℂ)
  let pqPerpDiff : ℂ :=
    ((kPerp ePar p ^ 2 * kPar ePar q -
      kPar ePar p * (kPerpVec ePar p ⬝ᵥ kPerpVec ePar q) : ℝ) : ℂ)
  let eParC : Fin 3 → ℂ := fun i ↦ (ePar i : ℂ)
  let torQPerp : Fin 3 → ℂ := fun i ↦ ((kPerpVec ePar q ⨯₃ ePar) i : ℂ)
  Complex.I •
    ((kPerp ePar q ^ 2 : ℂ) •
      ((Complex.I * φp * φq * pqPerpDiff) • torQPerp +
        (φp * ψq * pqPerpDiff) • eParC -
        (ψp * φq * qpTriple) • torQPerp +
        (Complex.I * ψp * ψq * qpTriple) • eParC))

/-- Combined anisotropic nonlinear integrand `widehat{NL}(k)` (`arxiv-v1.tex:189-192`,
equation (17)). -/
noncomputable def nonlinearCombinedAnisotropic (ePar p q : Fin 3 → ℝ) (ψp φp ψq φq : ℂ) :
    Fin 3 → ℂ :=
  let pqTriple : ℂ := ((ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q) : ℝ) : ℂ)
  let eParC : Fin 3 → ℂ := fun i ↦ (ePar i : ℂ)
  let torQPerp : Fin 3 → ℂ := fun i ↦ ((kPerpVec ePar q ⨯₃ ePar) i : ℂ)
  (φp * φq * (kPerp ePar p ^ 2 : ℂ) * (kPerp ePar q ^ 2 : ℂ) * pqTriple) • eParC +
    (Complex.I * φp * ψq * (kPerp ePar p ^ 2 : ℂ) * pqTriple) • torQPerp -
    (Complex.I * ψp * φq * (kPerp ePar q ^ 2 : ℂ) * pqTriple) • torQPerp -
    (ψp * ψq * (kPerp ePar q ^ 2 : ℂ) * pqTriple) • eParC

private theorem triple_swap_perp (ePar p q : Fin 3 → ℝ) :
    ePar ⬝ᵥ (kPerpVec ePar q ⨯₃ kPerpVec ePar p) =
      -(ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) := by
  rw [← cross_anticomm, dotProduct_neg]

/-- Exact difference `nonlinearTerm1Anisotropic - nonlinearTerm2Anisotropic` showing that it
equals `nonlinearCombinedAnisotropic` up to explicit `O(k_∥)` terms proportional to
`p_∥ (p_⊥ · q_⊥) - p_⊥² q_∥` (`arxiv-v1.tex:188-192`). -/
theorem nonlinearTerm1Anisotropic_sub_nonlinearTerm2Anisotropic (ePar p q : Fin 3 → ℝ)
    (ψp φp ψq φq : ℂ) :
    nonlinearTerm1Anisotropic ePar p q ψp φp ψq φq -
        nonlinearTerm2Anisotropic ePar p q ψp φp ψq φq =
      nonlinearCombinedAnisotropic ePar p q ψp φp ψq φq +
        ((kPar ePar p * (kPerpVec ePar p ⬝ᵥ kPerpVec ePar q) -
            kPerp ePar p ^ 2 * kPar ePar q : ℝ) : ℂ) •
          ((-(kPerp ePar q ^ 2 : ℂ) * (φp * φq) + ψp * ψq) •
              (fun i ↦ ((kPerpVec ePar q ⨯₃ ePar) i : ℂ)) +
            (Complex.I * (kPerp ePar q ^ 2 : ℂ) * (φp * ψq - ψp * φq)) •
              (fun i ↦ (ePar i : ℂ))) := by
  have htriple : ((ePar ⬝ᵥ (kPerpVec ePar q ⨯₃ kPerpVec ePar p) : ℝ) : ℂ) =
      -((ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q) : ℝ) : ℂ) := by
    exact_mod_cast triple_swap_perp ePar p q
  ext i
  simp only [nonlinearTerm1Anisotropic, nonlinearTerm2Anisotropic, nonlinearCombinedAnisotropic,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [htriple]; push_cast; ring_nf; simp only [Complex.I_sq]; ring

/-- When `p_∥ = 0` and `q_∥ = 0`, `nonlinearTerm1Anisotropic - nonlinearTerm2Anisotropic`
equals `nonlinearCombinedAnisotropic` (equation (17)) identically (`arxiv-v1.tex:188-192`). -/
theorem nonlinearTerm1Anisotropic_sub_nonlinearTerm2Anisotropic_of_kPar_zero
    (ePar p q : Fin 3 → ℝ) (hpPar : kPar ePar p = 0) (hqPar : kPar ePar q = 0)
    (ψp φp ψq φq : ℂ) :
    nonlinearTerm1Anisotropic ePar p q ψp φp ψq φq -
        nonlinearTerm2Anisotropic ePar p q ψp φp ψq φq =
      nonlinearCombinedAnisotropic ePar p q ψp φp ψq φq := by
  rw [nonlinearTerm1Anisotropic_sub_nonlinearTerm2Anisotropic, hpPar, hqPar]; simp

/-! ### Anisotropic canonical reconstruction and symmetrization (Eqs. 18–20) -/

/-- Anisotropic toroidal potential `ψHat_k = -(1 / (2 k_⊥)) ∑_s s A_k^s` (`arxiv-v1.tex:197`,
equation (18a)). -/
noncomputable def anisoPsiHat (ePar k : Fin 3 → ℝ) (A : Polarity → ℂ) : ℂ :=
  -(1 / (2 * (kPerp ePar k : ℂ))) * Polarity.sum (fun s ↦ (s.toReal : ℂ) * A s)

/-- Anisotropic poloidal potential `φHat_k = (1 / (2 k_⊥²)) ∑_s A_k^s` (`arxiv-v1.tex:198`,
equation (18b)). -/
noncomputable def anisoPhiHat (ePar k : Fin 3 → ℝ) (A : Polarity → ℂ) : ℂ :=
  (1 / (2 * (kPerp ePar k ^ 2 : ℂ))) * Polarity.sum A

/-- Single-polarity-pair contribution to the canonical anisotropic nonlinear integrand
(`arxiv-v1.tex:203-206`, equation (19)). -/
noncomputable def nonlinearCanonicalTerm (ePar p q : Fin 3 → ℝ) (Ap Aq : Polarity → ℂ)
    (sp sq : Polarity) : Fin 3 → ℂ :=
  let triple : ℂ := ((ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q) : ℝ) : ℂ)
  let eParC : Fin 3 → ℂ := fun i ↦ (ePar i : ℂ)
  let torQPerp : Fin 3 → ℂ := fun i ↦ ((kPerpVec ePar q ⨯₃ ePar) i : ℂ)
  let amp : ℂ := Ap sp * Aq sq
  ((1 / 4 : ℂ) * amp * triple) • eParC -
    ((Complex.I / 4) * amp * ((sq.toReal : ℂ) / (kPerp ePar q : ℂ)) * triple) • torQPerp +
    ((Complex.I / 4) * amp * ((sp.toReal : ℂ) / (kPerp ePar p : ℂ)) * triple) • torQPerp -
    ((1 / 4 : ℂ) * amp * (sp.toReal : ℂ) * (sq.toReal : ℂ) *
      ((kPerp ePar q : ℂ) / (kPerp ePar p : ℂ)) * triple) • eParC

/-- Expansion of `nonlinearCombinedAnisotropic` in terms of the canonical amplitudes `A_p^{s_p}`
and `A_q^{s_q}` (`arxiv-v1.tex:203-206`, equation (19)). -/
theorem nonlinearCombinedAnisotropic_canonical (ePar p q : Fin 3 → ℝ)
    (hp : kPerp ePar p ≠ 0) (hq : kPerp ePar q ≠ 0) (Ap Aq : Polarity → ℂ) :
    nonlinearCombinedAnisotropic ePar p q
        (anisoPsiHat ePar p Ap) (anisoPhiHat ePar p Ap)
        (anisoPsiHat ePar q Aq) (anisoPhiHat ePar q Aq) =
      (nonlinearCanonicalTerm ePar p q Ap Aq .pos .pos +
        nonlinearCanonicalTerm ePar p q Ap Aq .pos .neg) +
      (nonlinearCanonicalTerm ePar p q Ap Aq .neg .pos +
        nonlinearCanonicalTerm ePar p q Ap Aq .neg .neg) := by
  have hpC : (kPerp ePar p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hqC : (kPerp ePar q : ℂ) ≠ 0 := by exact_mod_cast hq
  ext i
  simp only [nonlinearCombinedAnisotropic, nonlinearCanonicalTerm, anisoPsiHat, anisoPhiHat,
    Polarity.sum_def, Polarity.toReal_pos, Polarity.toReal_neg, Complex.ofReal_one,
    Complex.ofReal_neg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hpC, hqC]; ring

/-- Symmetrized `(p, s_p) ↔ (q, s_q)` canonical nonlinear integrand (`arxiv-v1.tex:210-214`,
equation (20)). -/
noncomputable def nonlinearSymmCanonicalTerm (ePar k p q : Fin 3 → ℝ) (Ap Aq : Polarity → ℂ)
    (sp sq : Polarity) : Fin 3 → ℂ :=
  let pref : ℂ := Ap sp * Aq sq *
    (((ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) /
      (kPerp ePar p * kPerp ePar q) : ℝ) : ℂ)
  let eParC : Fin 3 → ℂ := fun i ↦ (ePar i : ℂ)
  let torKPerp : Fin 3 → ℂ := fun i ↦ ((kPerpVec ePar k ⨯₃ ePar) i : ℂ)
  ((1 / 8 : ℂ) * pref * ((kPerp ePar p ^ 2 - kPerp ePar q ^ 2 : ℝ) : ℂ) *
      (sp.toReal : ℂ) * (sq.toReal : ℂ)) • eParC +
    ((Complex.I / 8) * pref *
      ((sp.toReal : ℂ) * (kPerp ePar q : ℂ) - (sq.toReal : ℂ) * (kPerp ePar p : ℂ))) •
      torKPerp

/-- Averaging the `(p, s_p)` and `(q, s_q)` canonical contributions on `k_⊥ = p_⊥ + q_⊥`
yields equation (20) (`arxiv-v1.tex:210-214`). -/
theorem nonlinearCombinedAnisotropic_symm (ePar k p q : Fin 3 → ℝ)
    (hp : kPerp ePar p ≠ 0) (hq : kPerp ePar q ≠ 0)
    (hvec : kPerpVec ePar k = kPerpVec ePar p + kPerpVec ePar q)
    (Ap Aq : Polarity → ℂ) (sp sq : Polarity) :
    (1 / 2 : ℂ) •
        (nonlinearCanonicalTerm ePar p q Ap Aq sp sq +
          nonlinearCanonicalTerm ePar q p Aq Ap sq sp) =
      nonlinearSymmCanonicalTerm ePar k p q Ap Aq sp sq := by
  have hpC : (kPerp ePar p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hqC : (kPerp ePar q : ℂ) ≠ 0 := by exact_mod_cast hq
  have htriple : ((ePar ⬝ᵥ (kPerpVec ePar q ⨯₃ kPerpVec ePar p) : ℝ) : ℂ) =
      -((ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q) : ℝ) : ℂ) := by
    exact_mod_cast triple_swap_perp ePar p q
  have htor : ∀ i : Fin 3,
      ((kPerpVec ePar k ⨯₃ ePar) i : ℂ) =
        ((kPerpVec ePar p ⨯₃ ePar) i : ℂ) + ((kPerpVec ePar q ⨯₃ ePar) i : ℂ) := by
    intro i
    have hk : kPerpVec ePar k ⨯₃ ePar =
        kPerpVec ePar p ⨯₃ ePar + kPerpVec ePar q ⨯₃ ePar := by
      rw [hvec, map_add, LinearMap.add_apply]
    have hki := congr_fun hk i
    simp only [Pi.add_apply] at hki; exact_mod_cast hki
  ext i
  simp only [nonlinearCanonicalTerm, nonlinearSymmCanonicalTerm, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [htriple, htor i]; push_cast; field_simp [hpC, hqC]; ring

/-! ### Anisotropic Coriolis projection and wave amplitude equation (Eqs. 21–28) -/

/-- Anisotropic inertial wave angular frequency `ω_k = 2 Ω₀ k_∥ / k_⊥` (`k ≫ k_∥`,
`arxiv-v1.tex:224-227`). -/
noncomputable def anisoInertialFreq (Ω₀ : ℝ) (ePar k : Fin 3 → ℝ) : ℝ :=
  2 * Ω₀ * kPar ePar k / kPerp ePar k

/-- Anisotropic canonical wave amplitude `A_k^s = k_⊥² φHat_k - s k_⊥ ψHat_k`
(`arxiv-v1.tex:230-234`). -/
noncomputable def anisoCanonicalVar (ePar k : Fin 3 → ℝ) (ψHat φHat : ℂ) (s : Polarity) : ℂ :=
  (kPerp ePar k ^ 2 : ℂ) * φHat - (s.toReal : ℂ) * (kPerp ePar k : ℂ) * ψHat

private theorem linear_comb_ePar_toroidal_eq_zero {ePar : Fin 3 → ℝ} (he : ePar ⬝ᵥ ePar = 1)
    {k : Fin 3 → ℝ} (hk : 0 < kPerp ePar k) {α β : ℂ}
    (h : α • (fun i ↦ (ePar i : ℂ)) + β • (fun i ↦ ((k ⨯₃ ePar) i : ℂ)) = 0) :
    α = 0 ∧ β = 0 := by
  have horth : (∑ i : Fin 3, (ePar i : ℂ) * ((k ⨯₃ ePar) i : ℂ)) = 0 := by
    have hdot : ePar ⬝ᵥ (k ⨯₃ ePar) = 0 := dot_cross_self k ePar
    simp only [dotProduct, Fin.sum_univ_three] at hdot ⊢; exact_mod_cast hdot
  have hnorm1 : (∑ i : Fin 3, (ePar i : ℂ) * (ePar i : ℂ)) = 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at he ⊢; exact_mod_cast he
  have hnorm2 : (∑ i : Fin 3, ((k ⨯₃ ePar) i : ℂ) * ((k ⨯₃ ePar) i : ℂ)) =
      ((kPerp ePar k ^ 2 : ℝ) : ℂ) := by
    have hdot := norm_sq_kCrossEPar he k
    simp only [dotProduct, Fin.sum_univ_three] at hdot ⊢; exact_mod_cast hdot
  have h1 : ∑ i : Fin 3, (α * (ePar i : ℂ) + β * ((k ⨯₃ ePar) i : ℂ)) * (ePar i : ℂ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi := congr_fun h i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi; rw [hi, zero_mul]
  have h2 : ∑ i : Fin 3, (α * (ePar i : ℂ) + β * ((k ⨯₃ ePar) i : ℂ)) *
      ((k ⨯₃ ePar) i : ℂ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi := congr_fun h i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi; rw [hi, zero_mul]
  have eq1 : α = 0 := by
    have hsum : ∑ i : Fin 3, (α * (ePar i : ℂ) + β * ((k ⨯₃ ePar) i : ℂ)) * (ePar i : ℂ) =
        α * (∑ i : Fin 3, (ePar i : ℂ) * (ePar i : ℂ)) +
          β * (∑ i : Fin 3, (ePar i : ℂ) * ((k ⨯₃ ePar) i : ℂ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hnorm1, horth, mul_one, mul_zero, add_zero] at h1; exact h1
  have eq2 : β * ((kPerp ePar k ^ 2 : ℝ) : ℂ) = 0 := by
    have hsum : ∑ i : Fin 3, (α * (ePar i : ℂ) + β * ((k ⨯₃ ePar) i : ℂ)) *
        ((k ⨯₃ ePar) i : ℂ) =
        α * (∑ i : Fin 3, (ePar i : ℂ) * ((k ⨯₃ ePar) i : ℂ)) +
          β * (∑ i : Fin 3, ((k ⨯₃ ePar) i : ℂ) * ((k ⨯₃ ePar) i : ℂ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, horth, hnorm2, mul_zero, zero_add] at h2; exact h2
  have hc2 : ((kPerp ePar k ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hk.ne'
  exact ⟨eq1, (mul_eq_zero.mp eq2).resolve_right hc2⟩

/-- Projection of the anisotropic rotating Euler equation onto `e_∥` and `k × e_∥`
(`arxiv-v1.tex:218-228`, equations (21)–(22b)). -/
theorem anisoCoriolisProjection {ePar : Fin 3 → ℝ} (he : ePar ⬝ᵥ ePar = 1) {k : Fin 3 → ℝ}
    (hk : 0 < kPerp ePar k) (Ω₀ : ℝ) (ψHat φHat dψHat dφHat rhsΨ rhsΦ : ℂ) :
    ((dψHat - (2 : ℂ) * Complex.I * (Ω₀ : ℂ) * (kPar ePar k : ℂ) * φHat) *
          (kPerp ePar k ^ 2 : ℂ)) • (fun i ↦ (ePar i : ℂ)) +
        (Complex.I * (kPerp ePar k ^ 2 : ℂ) * dφHat +
          (2 : ℂ) * (Ω₀ : ℂ) * (kPar ePar k : ℂ) * ψHat) •
          (fun i ↦ ((k ⨯₃ ePar) i : ℂ)) =
      (rhsΨ * (kPerp ePar k ^ 2 : ℂ)) • (fun i ↦ (ePar i : ℂ)) +
        (Complex.I * (kPerp ePar k ^ 2 : ℂ) * rhsΦ) • (fun i ↦ ((k ⨯₃ ePar) i : ℂ)) ↔
      dψHat - Complex.I * (anisoInertialFreq Ω₀ ePar k : ℂ) * (kPerp ePar k : ℂ) * φHat =
          rhsΨ ∧
        dφHat - Complex.I * (anisoInertialFreq Ω₀ ePar k : ℂ) *
            (ψHat / (kPerp ePar k : ℂ)) = rhsΦ := by
  have hkC : (kPerp ePar k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkSqC : (kPerp ePar k ^ 2 : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hk.ne'
  constructor
  · intro hvec
    have hcomb :
        (((dψHat - (2 : ℂ) * Complex.I * (Ω₀ : ℂ) * (kPar ePar k : ℂ) * φHat) - rhsΨ) *
            (kPerp ePar k ^ 2 : ℂ)) • (fun i ↦ (ePar i : ℂ)) +
          (Complex.I * (kPerp ePar k ^ 2 : ℂ) * (dφHat - rhsΦ) +
            (2 : ℂ) * (Ω₀ : ℂ) * (kPar ePar k : ℂ) * ψHat) •
            (fun i ↦ ((k ⨯₃ ePar) i : ℂ)) = 0 := by
      ext i
      have hi := congr_fun hvec i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linear_combination hi
    obtain ⟨hα, hβ⟩ := linear_comb_ePar_toroidal_eq_zero he hk hcomb
    have h1 : (dψHat - (2 : ℂ) * Complex.I * (Ω₀ : ℂ) * (kPar ePar k : ℂ) * φHat) - rhsΨ = 0 :=
      (mul_eq_zero.mp hα).resolve_right hkSqC
    refine ⟨?_, ?_⟩
    · simp only [anisoInertialFreq]; push_cast; field_simp [hkC]; linear_combination h1
    · simp only [anisoInertialFreq]; push_cast; field_simp [Complex.I_ne_zero, hkC]
      have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -Complex.I * hβ +
        (dφHat * (kPerp ePar k : ℂ) ^ 2 - (kPerp ePar k : ℂ) ^ 2 * rhsΦ) * hIsq
  · rintro ⟨hdψ, hdφ⟩
    ext i
    simp only [anisoInertialFreq] at hdψ hdφ
    push_cast at hdψ hdφ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdψ' := sub_eq_iff_eq_add.mp hdψ
    have hdφ' := sub_eq_iff_eq_add.mp hdφ
    have h1 : dψHat - (2 : ℂ) * Complex.I * (Ω₀ : ℂ) * (kPar ePar k : ℂ) * φHat = rhsΨ := by
      rw [hdψ']; field_simp [hkC]; ring
    have h2 : Complex.I * (kPerp ePar k ^ 2 : ℂ) * dφHat +
        (2 : ℂ) * (Ω₀ : ℂ) * (kPar ePar k : ℂ) * ψHat =
        Complex.I * (kPerp ePar k ^ 2 : ℂ) * rhsΦ := by
      rw [hdφ']; field_simp [hkC]; ring_nf; simp only [Complex.I_sq]; ring
    rw [h1, h2]

/-- Algebraic difference-of-squares factorization
`q_⊥² - p_⊥² = (s_q q_⊥ - s_p p_⊥)(s_p p_⊥ + s_q q_⊥)` (`arxiv-v1.tex:238`, equation (24)). -/
theorem kPerp_sq_sub_eq (ePar p q : Fin 3 → ℝ) (sp sq : Polarity) :
    kPerp ePar q ^ 2 - kPerp ePar p ^ 2 =
      (sq.toReal * kPerp ePar q - sp.toReal * kPerp ePar p) *
        (sp.toReal * kPerp ePar p + sq.toReal * kPerp ePar q) := by
  linear_combination kPerp ePar p ^ 2 * sp.toReal_sq - kPerp ePar q ^ 2 * sq.toReal_sq

/-- Canonical anisotropic nonlinear evolution equation (`arxiv-v1.tex:232-244`, equations (23)
and (25)): combining equations (22a)–(22b) into `A_k^s = k_⊥² φHat_k - s k_⊥ ψHat_k` yields
`∂_t A_k^s + i s ω_k A_k^s = ∑ s s_p s_q ((e_∥ · (p_⊥ × q_⊥)) / (8 k_⊥ p_⊥ q_⊥)) (s_q q_⊥ - s_p p_⊥)
(s k_⊥ + s_p p_⊥ + s_q q_⊥) A_p^{s_p} A_q^{s_q}`. -/
theorem canonicalVar_aniso_nonlinear_rhs (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ)
    (hk : kPerp ePar k ≠ 0) (hp : kPerp ePar p ≠ 0) (hq : kPerp ePar q ≠ 0)
    (ψHat φHat dψHat dφHat : ℂ) (Ap Aq : Polarity → ℂ) (s : Polarity)
    (hdψ : dψHat - Complex.I * (anisoInertialFreq Ω₀ ePar k : ℂ) * (kPerp ePar k : ℂ) * φHat =
      Polarity.sum (fun sp ↦ Polarity.sum (fun sq ↦
        Ap sp * Aq sq *
          (((ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) /
            (8 * kPerp ePar k ^ 2 * kPerp ePar p * kPerp ePar q) : ℝ) : ℂ) *
          ((kPerp ePar p ^ 2 - kPerp ePar q ^ 2 : ℝ) : ℂ) *
          (sp.toReal : ℂ) * (sq.toReal : ℂ))))
    (hdφ : dφHat - Complex.I * (anisoInertialFreq Ω₀ ePar k : ℂ) *
        (ψHat / (kPerp ePar k : ℂ)) =
      Polarity.sum (fun sp ↦ Polarity.sum (fun sq ↦
        Ap sp * Aq sq *
          (((ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) /
            (8 * kPerp ePar k ^ 2 * kPerp ePar p * kPerp ePar q) : ℝ) : ℂ) *
          ((sp.toReal : ℂ) * (kPerp ePar q : ℂ) - (sq.toReal : ℂ) * (kPerp ePar p : ℂ))))) :
    anisoCanonicalVar ePar k dψHat dφHat s +
        Complex.I * (s.toReal : ℂ) * (anisoInertialFreq Ω₀ ePar k : ℂ) *
          anisoCanonicalVar ePar k ψHat φHat s =
      Polarity.sum (fun sp ↦ Polarity.sum (fun sq ↦
        (s.toReal : ℂ) * (sp.toReal : ℂ) * (sq.toReal : ℂ) *
          (((ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) /
            (8 * kPerp ePar k * kPerp ePar p * kPerp ePar q) : ℝ) : ℂ) *
          ((sq.toReal : ℂ) * (kPerp ePar q : ℂ) - (sp.toReal : ℂ) * (kPerp ePar p : ℂ)) *
          ((s.toReal : ℂ) * (kPerp ePar k : ℂ) + (sp.toReal : ℂ) * (kPerp ePar p : ℂ) +
            (sq.toReal : ℂ) * (kPerp ePar q : ℂ)) *
          Ap sp * Aq sq)) := by
  have hkC : (kPerp ePar k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hpC : (kPerp ePar p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hqC : (kPerp ePar q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hcomb :
      anisoCanonicalVar ePar k dψHat dφHat s +
          Complex.I * (s.toReal : ℂ) * (anisoInertialFreq Ω₀ ePar k : ℂ) *
            anisoCanonicalVar ePar k ψHat φHat s =
        (kPerp ePar k ^ 2 : ℂ) *
            (dφHat - Complex.I * (anisoInertialFreq Ω₀ ePar k : ℂ) *
              (ψHat / (kPerp ePar k : ℂ))) -
          (s.toReal : ℂ) * (kPerp ePar k : ℂ) *
            (dψHat - Complex.I * (anisoInertialFreq Ω₀ ePar k : ℂ) *
              (kPerp ePar k : ℂ) * φHat) := by
    simp only [anisoCanonicalVar]; field_simp [hkC]; ring_nf; simp only [ofReal_toReal_sq]; ring
  rw [hcomb, hdφ, hdψ]
  simp only [Polarity.sum_def, Polarity.toReal_pos, Polarity.toReal_neg, Complex.ofReal_one,
    Complex.ofReal_neg]
  push_cast; field_simp [hkC, hpC, hqC]; ring_nf; simp only [ofReal_toReal_sq]; ring

/-- Interaction representation `A_k^s(t) = ε a_k^s(t) exp(-i s ω_k t)` (`arxiv-v1.tex:248`,
equation (26)). -/
noncomputable def interactionAmplitude (ε ωk t : ℝ) (s : Polarity) (a : ℂ) : ℂ :=
  (ε : ℂ) * a * Complex.exp (-Complex.I * (s.toReal : ℂ) * (ωk : ℂ) * (t : ℂ))

/-- Fast-time derivative of the interaction amplitude `A_k^s(t) = ε a_k^s(t) exp(-i s ω_k t)`:
`∂_t A_k^s + i s ω_k A_k^s = ε (∂_t a_k^s) exp(-i s ω_k t)` (`arxiv-v1.tex:248-252`). -/
theorem hasDerivAt_interactionAmplitude (ε ωk : ℝ) (s : Polarity) (a : ℝ → ℂ) (da : ℂ) (t : ℝ)
    (ha : HasDerivAt a da t) :
    HasDerivAt (fun τ : ℝ ↦ interactionAmplitude ε ωk τ s (a τ))
      ((ε : ℂ) * da * Complex.exp (-Complex.I * (s.toReal : ℂ) * (ωk : ℂ) * (t : ℂ)) -
        Complex.I * (s.toReal : ℂ) * (ωk : ℂ) * interactionAmplitude ε ωk t s (a t)) t := by
  have hexp : HasDerivAt
      (fun τ : ℝ ↦ Complex.exp (-Complex.I * (s.toReal : ℂ) * (ωk : ℂ) * (τ : ℂ)))
      ((-Complex.I * (s.toReal : ℂ) * (ωk : ℂ)) *
        Complex.exp (-Complex.I * (s.toReal : ℂ) * (ωk : ℂ) * (t : ℂ))) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -Complex.I * (s.toReal : ℂ) * (ωk : ℂ) * (τ : ℂ))
        (-Complex.I * (s.toReal : ℂ) * (ωk : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
        (-Complex.I * (s.toReal : ℂ) * (ωk : ℂ))
    simpa [mul_comm, mul_left_comm, mul_assoc] using hlin.cexp
  refine ((ha.const_mul (ε : ℂ)).mul hexp).congr_deriv ?_
  simp only [interactionAmplitude]; ring

/-- Three-wave frequency mismatch `Ω_{k,pq} = s ω_k - s_p ω_p - s_q ω_q`
(`arxiv-v1.tex:254`). -/
def freqMismatch (ωk ωp ωq : ℝ) (s sp sq : Polarity) : ℝ :=
  s.toReal * ωk - sp.toReal * ωp - sq.toReal * ωq

/-- Three-wave coupling coefficient `L_{kpq}^{s s_p s_q}` in the anisotropic wave amplitude
equation (`arxiv-v1.tex:256-257`, equation (28)). -/
noncomputable def couplingCoeff (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ) (s sp sq : Polarity) : ℝ :=
  inertialFreq Ω₀ ePar k *
    ((ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) /
      (8 * kPerp ePar k * kPerp ePar p * kPerp ePar q)) *
    (sp.toReal * sq.toReal) *
    ((sq.toReal * kPerp ePar q - sp.toReal * kPerp ePar p) /
      (s.toReal * inertialFreq Ω₀ ePar k)) *
    (s.toReal * kPerp ePar k + sp.toReal * kPerp ePar p + sq.toReal * kPerp ePar q)

/-- Wave amplitude integrand equivalence (`arxiv-v1.tex:252`, equation (27)): substituting
`A_k^s = ε a_k^s exp(-i s ω_k t)` into equation (25) and dividing by `ε exp(-i s ω_k t)`
produces `ε L_{kpq}^{s s_p s_q} a_p^{s_p} a_q^{s_q} exp(i Ω_{k,pq} t)`. -/
theorem waveAmplitude_integrand_eq {ε : ℝ} (hε : ε ≠ 0) (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ)
    (hωk : inertialFreq Ω₀ ePar k ≠ 0) (s sp sq : Polarity) (ap aq : ℂ) (t : ℝ) :
    (Complex.exp (Complex.I * (s.toReal : ℂ) * (inertialFreq Ω₀ ePar k : ℂ) * (t : ℂ)) /
          (ε : ℂ)) *
        ((s.toReal : ℂ) * (sp.toReal : ℂ) * (sq.toReal : ℂ) *
          (((ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) /
            (8 * kPerp ePar k * kPerp ePar p * kPerp ePar q) : ℝ) : ℂ) *
          ((sq.toReal : ℂ) * (kPerp ePar q : ℂ) - (sp.toReal : ℂ) * (kPerp ePar p : ℂ)) *
          ((s.toReal : ℂ) * (kPerp ePar k : ℂ) + (sp.toReal : ℂ) * (kPerp ePar p : ℂ) +
            (sq.toReal : ℂ) * (kPerp ePar q : ℂ)) *
          interactionAmplitude ε (inertialFreq Ω₀ ePar p) t sp ap *
          interactionAmplitude ε (inertialFreq Ω₀ ePar q) t sq aq) =
      (ε : ℂ) * (couplingCoeff Ω₀ ePar k p q s sp sq : ℂ) * ap * aq *
        Complex.exp (Complex.I *
          (freqMismatch (inertialFreq Ω₀ ePar k) (inertialFreq Ω₀ ePar p)
            (inertialFreq Ω₀ ePar q) s sp sq : ℂ) * (t : ℂ)) := by
  have hεC : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  have hωkC : (inertialFreq Ω₀ ePar k : ℂ) ≠ 0 := by exact_mod_cast hωk
  simp only [interactionAmplitude, couplingCoeff]
  push_cast
  have hexp :
      Complex.exp (Complex.I * ↑s.toReal * ↑(inertialFreq Ω₀ ePar k) * ↑t) *
          (Complex.exp (-Complex.I * ↑sp.toReal * ↑(inertialFreq Ω₀ ePar p) * ↑t) *
            Complex.exp (-Complex.I * ↑sq.toReal * ↑(inertialFreq Ω₀ ePar q) * ↑t)) =
        Complex.exp (Complex.I *
          ↑(freqMismatch (inertialFreq Ω₀ ePar k) (inertialFreq Ω₀ ePar p)
            (inertialFreq Ω₀ ePar q) s sp sq) * ↑t) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [freqMismatch]; push_cast; ring
  rw [← hexp]
  field_simp [hεC, hωkC, s.toReal_ne_zero]
  ring_nf; simp only [ofReal_toReal_sq, ofReal_toReal_pow_three]; ring

/-! ### Symmetries and vanishing properties of the coupling coefficient (Eqs. 29a–29f) -/

/-- Vanishing of `L_{kpq}^{s s_p s_q}` whenever `k_⊥ = 0`. -/
theorem couplingCoeff_eq_zero_of_kPerp_zero (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ)
    (hk : kPerp ePar k = 0) (s sp sq : Polarity) :
    couplingCoeff Ω₀ ePar k p q s sp sq = 0 := by
  simp [couplingCoeff, hk]

/-- Equation (29a) (`arxiv-v1.tex:262`): `L_{0pq}^{s s_p s_q} = 0`. -/
@[simp]
theorem couplingCoeff_zero_left (Ω₀ : ℝ) (ePar p q : Fin 3 → ℝ) (s sp sq : Polarity) :
    couplingCoeff Ω₀ ePar 0 p q s sp sq = 0 :=
  couplingCoeff_eq_zero_of_kPerp_zero Ω₀ ePar 0 p q (kPerp_zero ePar) s sp sq

/-- Equation (29b) (`arxiv-v1.tex:263`): `L_{kqp}^{s s_q s_p} = L_{kpq}^{s s_p s_q}`. -/
theorem couplingCoeff_swap_pq (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ) (s sp sq : Polarity) :
    couplingCoeff Ω₀ ePar k q p s sq sp = couplingCoeff Ω₀ ePar k p q s sp sq := by
  simp only [couplingCoeff]; rw [triple_swap_perp ePar p q]; ring

/-- Corrected equation (29c) (`arxiv-v1.tex:264`) on a resonant triad `k + p + q = 0` satisfying
the anisotropic resonance ratio `(s_q q_⊥ - s_p p_⊥) / (s ω_k) = (s k_⊥ - s_q q_⊥) / (s_p ω_p)`:
`L_{pkq}^{s_p s s_q} = +(s_p ω_p / (s ω_k)) L_{kpq}^{s s_p s_q}`. -/
theorem couplingCoeff_swap_kp_of_resonantTriad (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ)
    (s sp sq : Polarity) (hres : IsResonantTriad Ω₀ ePar k p q s sp sq)
    (hk : kPerp ePar k ≠ 0) (hp : kPerp ePar p ≠ 0)
    (hωk : inertialFreq Ω₀ ePar k ≠ 0) (hωp : inertialFreq Ω₀ ePar p ≠ 0)
    (hratio : (sq.toReal * kPerp ePar q - sp.toReal * kPerp ePar p) /
        (s.toReal * inertialFreq Ω₀ ePar k) =
      (s.toReal * kPerp ePar k - sq.toReal * kPerp ePar q) /
        (sp.toReal * inertialFreq Ω₀ ePar p)) :
    couplingCoeff Ω₀ ePar p k q sp s sq =
      ((sp.toReal * inertialFreq Ω₀ ePar p) / (s.toReal * inertialFreq Ω₀ ePar k)) *
        couplingCoeff Ω₀ ePar k p q s sp sq := by
  have hkvec : kPerpVec ePar k = -kPerpVec ePar p - kPerpVec ePar q := by
    have hk' : k = -p - q := by
      ext i; have hvi := congr_fun hres.2 i
      simp only [Pi.add_apply, Pi.zero_apply] at hvi
      simp only [Pi.sub_apply, Pi.neg_apply]; linarith
    rw [hk', kPerpVec_def, kPerpVec_def, kPerpVec_def, kPar_def, kPar_def, kPar_def, neg_sub_left]
    simp only [add_dotProduct, neg_dotProduct, neg_smul, add_smul]; abel
  have htriple : ePar ⬝ᵥ (kPerpVec ePar k ⨯₃ kPerpVec ePar q) =
      -(ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) := by
    rw [hkvec, map_sub, LinearMap.sub_apply, map_neg, LinearMap.neg_apply, cross_self,
      sub_zero, dotProduct_neg]
  have hratio' : (sq.toReal * kPerp ePar q - s.toReal * kPerp ePar k) /
      (sp.toReal * inertialFreq Ω₀ ePar p) =
      -((sq.toReal * kPerp ePar q - sp.toReal * kPerp ePar p) /
        (s.toReal * inertialFreq Ω₀ ePar k)) := by
    rw [hratio]; ring
  simp only [couplingCoeff]; rw [htriple, hratio']
  field_simp [hk, hp, hωk, hωp, s.toReal_ne_zero, sp.toReal_ne_zero]
  ring_nf; simp only [s.toReal_sq, sp.toReal_sq, toReal_pow_three, toReal_pow_four]; ring

/-- Anisotropic resonance ratio identity on the convolution manifold `k = p + q` with
`s ω_k - s_p ω_p - s_q ω_q = 0` (using `anisoInertialFreq`). -/
theorem convTriad_aniso_ratio_eq {Ω₀ : ℝ} (hΩ : Ω₀ ≠ 0) (ePar k p q : Fin 3 → ℝ)
    (s sp sq : Polarity)
    (hω : s.toReal * anisoInertialFreq Ω₀ ePar k - sp.toReal * anisoInertialFreq Ω₀ ePar p -
      sq.toReal * anisoInertialFreq Ω₀ ePar q = 0)
    (hvec : k = p + q)
    (hkPar : kPar ePar k ≠ 0) (hpPar : kPar ePar p ≠ 0)
    (hk : 0 < kPerp ePar k) (hp : 0 < kPerp ePar p) (hq : 0 < kPerp ePar q) :
    (sq.toReal * kPerp ePar q - sp.toReal * kPerp ePar p) /
        (s.toReal * anisoInertialFreq Ω₀ ePar k) =
      -((s.toReal * kPerp ePar k - sq.toReal * kPerp ePar q) /
        (sp.toReal * anisoInertialFreq Ω₀ ePar p)) := by
  have hωk_ne : s.toReal * anisoInertialFreq Ω₀ ePar k ≠ 0 := by
    simp only [anisoInertialFreq]
    exact mul_ne_zero s.toReal_ne_zero (div_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero hΩ) hkPar) hk.ne')
  have hωp_ne : sp.toReal * anisoInertialFreq Ω₀ ePar p ≠ 0 := by
    simp only [anisoInertialFreq]
    exact mul_ne_zero sp.toReal_ne_zero (div_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero hΩ) hpPar) hp.ne')
  have hpar_sum : kPar ePar k = kPar ePar p + kPar ePar q := by
    simpa [kPar_add] using congr_arg (kPar ePar) hvec
  have hkw : kPerp ePar k * anisoInertialFreq Ω₀ ePar k -
      kPerp ePar p * anisoInertialFreq Ω₀ ePar p -
      kPerp ePar q * anisoInertialFreq Ω₀ ePar q = 0 := by
    simp only [anisoInertialFreq]; field_simp [hk.ne', hp.ne', hq.ne']
    linear_combination 2 * Ω₀ * hpar_sum
  have hωq_eq : sq.toReal * anisoInertialFreq Ω₀ ePar q =
      s.toReal * anisoInertialFreq Ω₀ ePar k - sp.toReal * anisoInertialFreq Ω₀ ePar p := by
    linarith
  have hqωq_eq : kPerp ePar q * anisoInertialFreq Ω₀ ePar q =
      kPerp ePar k * anisoInertialFreq Ω₀ ePar k -
        kPerp ePar p * anisoInertialFreq Ω₀ ePar p := by
    linarith
  rw [← neg_div, div_eq_div_iff hωk_ne hωp_ne]
  calc
    (sq.toReal * kPerp ePar q - sp.toReal * kPerp ePar p) *
        (sp.toReal * anisoInertialFreq Ω₀ ePar p)
      = sq.toReal * kPerp ePar q * (sp.toReal * anisoInertialFreq Ω₀ ePar p) -
          sp.toReal ^ 2 * kPerp ePar p * anisoInertialFreq Ω₀ ePar p := by ring
    _ = sq.toReal * kPerp ePar q *
          (s.toReal * anisoInertialFreq Ω₀ ePar k - sq.toReal * anisoInertialFreq Ω₀ ePar q) -
          1 * kPerp ePar p * anisoInertialFreq Ω₀ ePar p := by rw [hωq_eq, sp.toReal_sq]; ring
    _ = sq.toReal * s.toReal * kPerp ePar q * anisoInertialFreq Ω₀ ePar k -
          sq.toReal ^ 2 * (kPerp ePar q * anisoInertialFreq Ω₀ ePar q) -
          kPerp ePar p * anisoInertialFreq Ω₀ ePar p := by ring
    _ = sq.toReal * s.toReal * kPerp ePar q * anisoInertialFreq Ω₀ ePar k -
          1 * (kPerp ePar k * anisoInertialFreq Ω₀ ePar k -
            kPerp ePar p * anisoInertialFreq Ω₀ ePar p) -
          kPerp ePar p * anisoInertialFreq Ω₀ ePar p := by rw [sq.toReal_sq, hqωq_eq]
    _ = -(s.toReal ^ 2 * kPerp ePar k * anisoInertialFreq Ω₀ ePar k) +
          sq.toReal * s.toReal * kPerp ePar q * anisoInertialFreq Ω₀ ePar k := by
          rw [s.toReal_sq]; ring
    _ = -(s.toReal * kPerp ePar k - sq.toReal * kPerp ePar q) *
          (s.toReal * anisoInertialFreq Ω₀ ePar k) := by ring

/-- Cyclic-negated permutation identity used in Section 3.2 (`arxiv-v1.tex:518-539`) on
`k_⊥ = p_⊥ + q_⊥` satisfying the convolution resonance ratio:
`L_{p,-q,k}^{s_p s_q s} = -(s_p ω_p / (s ω_k)) L_{kpq}^{s s_p s_q}`. -/
theorem couplingCoeff_cyclic_conv (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ) (s sp sq : Polarity)
    (hvec : kPerpVec ePar k = kPerpVec ePar p + kPerpVec ePar q)
    (hk : kPerp ePar k ≠ 0) (hp : kPerp ePar p ≠ 0)
    (hωk : inertialFreq Ω₀ ePar k ≠ 0) (hωp : inertialFreq Ω₀ ePar p ≠ 0)
    (hratio : (sq.toReal * kPerp ePar q - sp.toReal * kPerp ePar p) /
        (s.toReal * inertialFreq Ω₀ ePar k) =
      -((s.toReal * kPerp ePar k - sq.toReal * kPerp ePar q) /
        (sp.toReal * inertialFreq Ω₀ ePar p))) :
    couplingCoeff Ω₀ ePar p (-q) k sp sq s =
      -((sp.toReal * inertialFreq Ω₀ ePar p) / (s.toReal * inertialFreq Ω₀ ePar k)) *
        couplingCoeff Ω₀ ePar k p q s sp sq := by
  have htriple : ePar ⬝ᵥ (kPerpVec ePar (-q) ⨯₃ kPerpVec ePar k) =
      ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q) := by
    rw [kPerpVec_neg, hvec, map_neg, LinearMap.neg_apply, map_add, cross_self, add_zero,
      ← cross_anticomm, neg_neg]
  simp only [couplingCoeff, kPerp_neg]; rw [htriple, hratio]
  field_simp [hk, hp, hωk, hωp, s.toReal_ne_zero, sp.toReal_ne_zero]
  ring_nf; simp only [s.toReal_sq, sp.toReal_sq, toReal_pow_three, toReal_pow_four]; ring

/-- Counterexample to the printed sign in equation (29c) (`arxiv-v1.tex:264`):
for the genuine resonant triad `e_∥ = (0, 0, 1)`, `Ω₀ = 1`, `k = (-1, 2, -1)`,
`p = (-1, -1, 2)`, `q = (2, -1, -1)`, `s = s_p = s_q = +1`, we have
`L_{pkq}^{+++} = 0` whereas `-(s_p ω_p / (s ω_k)) L_{kpq}^{+++} = 2 L_{kpq}^{+++} ≠ 0`. -/
theorem counterexample_eq29c_sign :
    let ePar : Fin 3 → ℝ := ![0, 0, 1]
    let k : Fin 3 → ℝ := ![-1, 2, -1]
    let p : Fin 3 → ℝ := ![-1, -1, 2]
    let q : Fin 3 → ℝ := ![2, -1, -1]
    IsResonantTriad 1 ePar k p q .pos .pos .pos ∧
      couplingCoeff 1 ePar p k q .pos .pos .pos ≠
        -((Polarity.pos.toReal * inertialFreq 1 ePar p) /
          (Polarity.pos.toReal * inertialFreq 1 ePar k)) *
          couplingCoeff 1 ePar k p q .pos .pos .pos := by
  intro ePar k p q
  have hk_wn : waveNumber k = Real.sqrt 6 := by
    rw [waveNumber_def, waveNumberSq_def]; congr 1
    simp [k, dotProduct, Fin.sum_univ_three]; norm_num
  have hp_wn : waveNumber p = Real.sqrt 6 := by
    rw [waveNumber_def, waveNumberSq_def]; congr 1
    simp [p, dotProduct, Fin.sum_univ_three]; norm_num
  have hq_wn : waveNumber q = Real.sqrt 6 := by
    rw [waveNumber_def, waveNumberSq_def]; congr 1
    simp [q, dotProduct, Fin.sum_univ_three]; norm_num
  have hk_par : kPar ePar k = -1 := by rw [kPar_def]; simp [ePar, k, dotProduct, Fin.sum_univ_three]
  have hp_par : kPar ePar p = 2 := by rw [kPar_def]; simp [ePar, p, dotProduct, Fin.sum_univ_three]
  have hq_par : kPar ePar q = -1 := by rw [kPar_def]; simp [ePar, q, dotProduct, Fin.sum_univ_three]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [inertialFreq_def, inertialFreq_def, inertialFreq_def]
    simp only [Polarity.toReal_pos, one_mul, hk_wn, hp_wn, hq_wn, hk_par, hp_par, hq_par]; ring
  · ext i; fin_cases i <;> simp [k, p, q] <;> norm_num
  · have hkp_k : kPerpVec ePar k = ![-1, 2, 0] := by
      rw [kPerpVec_def, kPar_def]; ext i
      fin_cases i <;> simp [ePar, k, dotProduct, Fin.sum_univ_three]
    have hkp_p : kPerpVec ePar p = ![-1, -1, 0] := by
      rw [kPerpVec_def, kPar_def]; ext i
      fin_cases i <;> simp [ePar, p, dotProduct, Fin.sum_univ_three]
    have hkp_q : kPerpVec ePar q = ![2, -1, 0] := by
      rw [kPerpVec_def, kPar_def]; ext i
      fin_cases i <;> simp [ePar, q, dotProduct, Fin.sum_univ_three]
    have hk_perp : kPerp ePar k = Real.sqrt 5 := by
      rw [kPerp_def, waveNumberSq_def]; simp only [hkp_k, dotProduct, Fin.sum_univ_three]; norm_num
    have hp_perp : kPerp ePar p = Real.sqrt 2 := by
      rw [kPerp_def, waveNumberSq_def]; simp only [hkp_p, dotProduct, Fin.sum_univ_three]; norm_num
    have hq_perp : kPerp ePar q = Real.sqrt 5 := by
      rw [kPerp_def, waveNumberSq_def]; simp only [hkp_q, dotProduct, Fin.sum_univ_three]; norm_num
    have hL_pkq : couplingCoeff 1 ePar p k q .pos .pos .pos = 0 := by
      simp [couplingCoeff, Polarity.toReal_pos, hk_perp, hq_perp]
    have hωk : inertialFreq 1 ePar k = -2 / Real.sqrt 6 := by
      rw [inertialFreq_def]; simp only [hk_par, hk_wn]; ring
    have hωp : inertialFreq 1 ePar p = 4 / Real.sqrt 6 := by
      rw [inertialFreq_def]; simp only [hp_par, hp_wn]; ring
    have htriple_pq : ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q) = 3 := by
      simp [ePar, hkp_p, hkp_q, cross_apply, dotProduct, Fin.sum_univ_three]; norm_num
    have h52 : Real.sqrt 5 ≠ Real.sqrt 2 := fun h ↦ by
      have := congr_arg (fun x ↦ x ^ 2) h; norm_num at this
    have hL_kpq : couplingCoeff 1 ePar k p q .pos .pos .pos ≠ 0 := by
      simp only [couplingCoeff, Polarity.toReal_pos, one_mul, mul_one, htriple_pq, hk_perp,
        hp_perp, hq_perp, hωk]
      have hωk_ne : (-2 / Real.sqrt 6 : ℝ) ≠ 0 := by positivity
      have hfac : (3 / (8 * Real.sqrt 5 * Real.sqrt 2 * Real.sqrt 5) : ℝ) ≠ 0 := by positivity
      have hdiff : Real.sqrt 5 - Real.sqrt 2 ≠ 0 := sub_ne_zero.mpr h52
      have hsum : Real.sqrt 5 + Real.sqrt 2 + Real.sqrt 5 ≠ 0 := by positivity
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hωk_ne hfac) (div_ne_zero hdiff hωk_ne)) hsum
    rw [hL_pkq]; intro heq
    have hratio_ne : -((Polarity.pos.toReal * inertialFreq 1 ePar p) /
        (Polarity.pos.toReal * inertialFreq 1 ePar k)) ≠ 0 := by
      simp only [Polarity.toReal_pos, one_mul, hωk, hωp]
      have h1 : (4 / Real.sqrt 6 : ℝ) ≠ 0 := by positivity
      have h2 : (-2 / Real.sqrt 6 : ℝ) ≠ 0 := by positivity
      exact neg_ne_zero.mpr (div_ne_zero h1 h2)
    exact mul_ne_zero hratio_ne hL_kpq heq.symm

/-- Equation (29d) (`arxiv-v1.tex:265`): `L_{kpq}^{-s, -s_p, -s_q} = -L_{kpq}^{s s_p s_q}`. -/
theorem couplingCoeff_neg_pol (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ) (s sp sq : Polarity) :
    couplingCoeff Ω₀ ePar k p q (-s) (-sp) (-sq) = -couplingCoeff Ω₀ ePar k p q s sp sq := by
  simp only [couplingCoeff, Polarity.toReal_neg_pol]; ring

/-- Equation (29e) (`arxiv-v1.tex:266`): `L_{-k, p, q}^{s s_p s_q} = L_{kpq}^{s s_p s_q}`. -/
theorem couplingCoeff_neg_k (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ) (s sp sq : Polarity) :
    couplingCoeff Ω₀ ePar (-k) p q s sp sq = couplingCoeff Ω₀ ePar k p q s sp sq := by
  simp only [couplingCoeff, inertialFreq_neg, kPerp_neg]; ring

/-- Equation (29f) (`arxiv-v1.tex:267`): `L_{-k, -p, -q}^{s s_p s_q} = L_{kpq}^{s s_p s_q}`. -/
theorem couplingCoeff_neg_all (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ) (s sp sq : Polarity) :
    couplingCoeff Ω₀ ePar (-k) (-p) (-q) s sp sq = couplingCoeff Ω₀ ePar k p q s sp sq := by
  have hcross : kPerpVec ePar (-p) ⨯₃ kPerpVec ePar (-q) =
      kPerpVec ePar p ⨯₃ kPerpVec ePar q := by
    simp only [kPerpVec_neg, map_neg, LinearMap.neg_apply, neg_neg]
  simp only [couplingCoeff, inertialFreq_neg, kPerp_neg, hcross]; ring

/-- Vanishing of nonlinear coupling when `p_⊥` and `q_⊥` are collinear (`arxiv-v1.tex:272`). -/
theorem couplingCoeff_eq_zero_of_collinear (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ)
    (s sp sq : Polarity) (hcol : ∃ c : ℝ, kPerpVec ePar q = c • kPerpVec ePar p) :
    couplingCoeff Ω₀ ePar k p q s sp sq = 0 := by
  rcases hcol with ⟨c, hc⟩
  simp [couplingCoeff, hc, map_smul, cross_self]

/-- Symmetric collinearity vanishing when `p_⊥ = c q_⊥` (`arxiv-v1.tex:272`). -/
theorem couplingCoeff_eq_zero_of_collinear' (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ)
    (s sp sq : Polarity) (hcol : ∃ c : ℝ, kPerpVec ePar p = c • kPerpVec ePar q) :
    couplingCoeff Ω₀ ePar k p q s sp sq = 0 := by
  rcases hcol with ⟨c, hc⟩
  simp [couplingCoeff, hc, map_smul, cross_self]

/-- Vanishing of nonlinear coupling when `p_⊥ = q_⊥` and `s_p = s_q` (`arxiv-v1.tex:272`). -/
theorem couplingCoeff_eq_zero_of_eq_kPerp_eq_pol (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ)
    (s sp sq : Polarity) (hkp : kPerp ePar p = kPerp ePar q) (hpol : sp = sq) :
    couplingCoeff Ω₀ ePar k p q s sp sq = 0 := by
  simp [couplingCoeff, hkp, hpol]

end Papers.arxiv_2310_14640
