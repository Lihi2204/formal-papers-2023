module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anvar Reyimberganov, "Integration of the
   nonlinear Schrödinger equation with a self-consistent source and nonzero boundary
   conditions", arXiv:2301.04588v1, https://arxiv.org/abs/2301.04588. Original paper copyright (c)
   2023 Anvar Reyimberganov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04588.SolitonCaseBAsymptotics

/-!
# Joint Non-Vacuity Witness for Theorem 2 (Example 1, Case (B))

## Source correspondence
- Reference: Anvar Reyimberganov, *Integration of the nonlinear Schrödinger equation with a
  self-consistent source and nonzero boundary conditions*, `arXiv:2301.04588v1` (2023), Section 4.2
  (Theorem 2, `main.tex`, lines 565–570) and
  Section 4, Example 1, Case (B) (`\label{exm1}`, `main.tex`, lines 574–608).
- Main results: `theorem2_evolution_caseB_soliton`, `theorem2_evolution_caseB_example1`.

## Mathematical summary
This module constructs a complete, joint non-vacuity instantiation of `theorem2_evolution_caseB`
on `exampleSolitonParams` ($N = 1$, $\rho = 1$, $\nu = 4/5$, $\zeta = 3/5$, $c = 1$) with the
nontrivial Case (B) source $B_1(t) = 1$, $\beta_1(t) = i$ ($g(t) = 2t$), verifying every hypothesis
of `theorem2_evolution_caseB` together with `InPotentialClass` and `SatisfiesInitialDecay` under
standard Lean axioms.
-/

namespace Papers.arxiv_2301_04588

open Complex Matrix MeasureTheory Filter Topology

public section
noncomputable section

local notation:max "zpC " S:arg =>
  ((SolitonParams.zeta S : ℂ) + I * (SolitonParams.ν S : ℂ))
local notation:max "zmC " S:arg =>
  ((SolitonParams.zeta S : ℂ) - I * (SolitonParams.ν S : ℂ))
local notation:max "wpC " S:arg t:arg =>
  Complex.exp (I * (BoundaryParams.αPlus (SolitonParams.P S) : ℂ) -
    2 * I * (BoundaryParams.ρ (SolitonParams.P S) : ℂ) ^ 2 * (t : ℂ))
local notation:max "wpsC " S:arg t:arg =>
  Complex.exp (-I * (BoundaryParams.αPlus (SolitonParams.P S) : ℂ) +
    2 * I * (BoundaryParams.ρ (SolitonParams.P S) : ℂ) ^ 2 * (t : ℂ))
local notation:max "EpC " S:arg x:arg => (Real.exp (SolitonParams.ν S * x) : ℂ)
local notation:max "EmC " S:arg g:arg x:arg t:arg =>
  ((SolitonParams.c S : ℂ) *
    (Real.exp
      (-SolitonParams.ν S * x + 4 * SolitonParams.zeta S * SolitonParams.ν S * t - g t) : ℂ))
local notation:max "E0C " S:arg g:arg t:arg =>
  ((SolitonParams.c S : ℂ) *
    (Real.exp (4 * SolitonParams.zeta S * SolitonParams.ν S * t - g t) : ℂ))
local notation:max "qC " S:arg g:arg x:arg t:arg => (solQ S g x t : ℂ)

private theorem rho_sq_C (S : SolitonParams) :
    (S.P.ρ : ℂ) ^ 2 = (S.zeta : ℂ) ^ 2 + (S.ν : ℂ) ^ 2 := by exact_mod_cast S.zeta_sq_add_nu_sq.symm
private theorem I_pow3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, I_sq]; ring
private theorem I_pow4 : (I : ℂ) ^ 4 = 1 := by rw [pow_succ, I_pow3]; linear_combination -I_mul_I
private theorem I_pow5 : (I : ℂ) ^ 5 = I := by rw [pow_succ, I_pow4, one_mul]
private theorem star_I_C : star (I : ℂ) = -I := by rw [Complex.star_def, conj_I]
private theorem star_R_C (r : ℝ) : star (r : ℂ) = (r : ℂ) := by rw [Complex.star_def, conj_ofReal]
private theorem star_zp (S : SolitonParams) : star (zpC S) = zmC S := by
  simp only [star_add, star_mul, star_I_C, star_R_C]; ring
private theorem star_zm (S : SolitonParams) : star (zmC S) = zpC S := by
  simp only [star_sub, star_mul, star_I_C, star_R_C]; ring
private theorem zp_ne1 (S : SolitonParams) : (S.zeta : ℂ) + (S.ν : ℂ) * I ≠ 0 := by
  convert S.zeta_add_I_nu_ne_zero using 1; ring
private theorem zm_ne1 (S : SolitonParams) : (S.zeta : ℂ) - (S.ν : ℂ) * I ≠ 0 := by
  convert S.zeta_sub_I_nu_ne_zero using 1; ring
private theorem exp_neg_phase_eq_inv (α ρ t : ℝ) :
    Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) =
      (Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)))⁻¹ := by
  rw [← Complex.exp_neg]; congr 1; ring
private theorem star_exp_phase (α ρ t : ℝ) :
    star (Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))) =
      Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_sub, map_mul, map_pow, conj_I, conj_ofReal, map_ofNat]; ring
private theorem star_exp_neg_phase (α ρ t : ℝ) :
    star (Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))) =
      Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) := by
  rw [← star_exp_phase, star_star]
private theorem hasDerivAt_cexp_lin (c b : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ) + b))
      (c * Complex.exp (c * (x : ℂ) + b)) x :=
  ((((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).add_const b).cexp).congr_deriv
    (by simp; ring)
private theorem hasDerivAt_star_C {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ star (f y)) (star f') x := by
  simpa [Function.comp_def, Complex.star_def] using
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt x hf

/-! ### Section 1: Case (B) source `solitonCaseBG`, `h`, `adot`, and continuous auxiliaries -/

private def solitonCaseBAlpha (S : SolitonParams) : ℂ :=
  -(S.P.ρ : ℂ) ^ 2 / (2 * discreteP S.P.ρ S.zeta * ((S.zeta : ℂ) - discreteP S.P.ρ S.zeta))
private def solitonCaseBAdot (S : SolitonParams) : ℂ := -zpC S / (2 * (S.ν : ℂ) ^ 2)

private def solitonCaseBH (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) : Fin 2 → ℂ :=
  let D : ℂ := (solitonDenom S g x t : ℂ)
  vecTwo (D⁻¹ * ((-2 * (S.ν : ℂ) / zpC S) * (-2 * (x : ℂ) * (S.zeta : ℂ) - I) * E0C S g t +
      EpC S x ^ 2 - (zmC S / zpC S) * EmC S g x t ^ 2))
    ((wpC S t / D) * ((-2 * I * (S.ν : ℂ) / (S.P.ρ : ℂ)) * (-2 * (x : ℂ) * (S.zeta : ℂ) + I) *
      E0C S g t + (I * zmC S / (S.P.ρ : ℂ)) * EpC S x ^ 2 -
      (I * zpC S / (S.P.ρ : ℂ)) * EmC S g x t ^ 2))

private def solitonCaseBG (S : SolitonParams) (β₁ : ℝ → ℂ) (B₁ : ℝ → ℝ) (x t : ℝ) : Fin 2 → ℂ :=
  (β₁ t / solitonCaseBAdot S) • (pauli1 *ᵥ solitonPhiVec S (solitonGB β₁ B₁) (S.zeta : ℂ) x t) +
    pauli1 *ᵥ solitonCaseBH S (solitonGB β₁ B₁) x t

private theorem solitonFB_eq_alpha_psi (S : SolitonParams) (x t : ℝ) :
    solitonFB S solitonCaseBBetaConst solitonCaseBBConst x t =
      solitonCaseBAlpha S • solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x t := by
  rw [solitonFB_def, solitonPsiVec_zeta_eq, smul_smul, solitonCaseBGConst_def]
  dsimp only [solitonCaseBAlpha]
  rw [solitonCaseBBConst_apply, S.discreteP_zeta]; congr 1
  simp only [Complex.ofReal_one, mul_one]; ring

private theorem star_solitonCaseBAlpha (S : SolitonParams) :
    star (solitonCaseBAlpha S) =
      (S.P.ρ : ℂ) ^ 2 / (2 * discreteP S.P.ρ S.zeta * ((S.zeta : ℂ) + discreteP S.P.ρ S.zeta)) := by
  simpa only [Complex.ofReal_one, mul_one] using
    star_alpha_eq_of_alpha S.P (Bn := 1) (αn := solitonCaseBAlpha S)
      (by dsimp only [solitonCaseBAlpha]; simp only [Complex.ofReal_one, mul_one]; ring)

private theorem solitonPhiVec_zeta_entries (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    solitonPhiVec S g (S.zeta : ℂ) x t =
      (E0C S g t / (solitonDenom S g x t : ℂ)) •
        vecTwo 1 ((I * zpC S / (S.P.ρ : ℂ)) * wpC S t) := by
  rw [solitonPhiVec_zeta_eq_c_smul_solitonPsiVec, solitonPsiVec_zeta_eq, solitonScatteringData_c,
    smul_smul, vecTwo_smul, vecTwo_smul, vecTwo_inj,
    show Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) +
      4 * (S.zeta : ℂ) * (S.ν : ℂ) * (t : ℂ) - (g t : ℂ)) =
      Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
        (Real.exp (4 * S.zeta * S.ν * t - g t) : ℂ) by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring,
    S.exp_alphaMinus_eq t, exp_neg_phase_eq_inv]
  have hρ := S.rho_ne_zero; have hzm := S.zeta_sub_I_nu_ne_zero
  have hD := solitonDenom_ne_zero S g x t
  exact ⟨by field_simp [hρ, hzm, hD, Complex.exp_ne_zero]; ring_nf
            simp only [I_sq, I_pow4, rho_sq_C S]; ring, by field_simp [hρ, hzm, hD]⟩

private theorem solitonCaseBG_eq (S : SolitonParams) (x t : ℝ) :
    solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t =
      let D : ℂ := (solitonDenom S solitonCaseBGConst x t : ℂ)
      vecTwo ((wpC S t / D) * ((-2 * I * (S.ν : ℂ) / (S.P.ρ : ℂ)) *
            ((S.ν : ℂ) * I - 2 * (x : ℂ) * (S.zeta : ℂ) + I) * E0C S solitonCaseBGConst t +
          (I * zmC S / (S.P.ρ : ℂ)) * EpC S x ^ 2 -
          (I * zpC S / (S.P.ρ : ℂ)) * EmC S solitonCaseBGConst x t ^ 2))
        (D⁻¹ * ((-2 * (S.ν : ℂ) / zpC S) * ((S.ν : ℂ) * I - 2 * (x : ℂ) * (S.zeta : ℂ) - I) *
          E0C S solitonCaseBGConst t + EpC S x ^ 2 -
          (zmC S / zpC S) * EmC S solitonCaseBGConst x t ^ 2)) := by
  dsimp only [solitonCaseBG]
  rw [← solitonCaseBGConst_def, show solitonCaseBBetaConst t / solitonCaseBAdot S =
      -2 * I * (S.ν : ℂ) ^ 2 / zpC S by
    dsimp only [solitonCaseBAdot]; rw [solitonCaseBBetaConst_apply, neg_div, div_neg,
      div_div_eq_mul_div]; field_simp [S.nu_ne_zero, S.zeta_add_I_nu_ne_zero]]
  rw [solitonPhiVec_zeta_entries]; dsimp only [solitonCaseBH]
  rw [vecTwo_smul, pauli1_mulVec_vecTwo, pauli1_mulVec_vecTwo, vecTwo_smul, vecTwo_add, vecTwo_inj]
  have hρ := S.rho_ne_zero; have hzp := S.zeta_add_I_nu_ne_zero
  have hD := solitonDenom_ne_zero S solitonCaseBGConst x t
  exact ⟨by field_simp [hρ, hzp, hD]; ring, by field_simp [hzp, hD]; ring⟩

private theorem solitonCaseB_involution_props (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    solitonCaseBAdot S ≠ 0 ∧
      star (solitonCaseBAdot S) = Complex.exp (I * (S.P.theta : ℂ)) * solitonCaseBAdot S ∧
      vecInvolution (solitonPsiVec S g (S.zeta : ℂ) x t) =
        caseBGammaPlus S.P t S.zeta • solitonPsiVec S g (S.zeta : ℂ) x t ∧
      vecInvolution (solitonPhiVec S g (S.zeta : ℂ) x t) =
        star (caseBGammaMinus S.P t S.zeta) • solitonPhiVec S g (S.zeta : ℂ) x t ∧
      vecInvolution (solitonCaseBH S g x t) =
        (star (caseBGammaMinus S.P t S.zeta) / Complex.exp (I * (S.P.theta : ℂ))) •
          solitonCaseBH S g x t := by
  have hρ := S.rho_ne_zero; have hν := S.nu_ne_zero; have hD := solitonDenom_ne_zero S g x t
  have hzp := S.zeta_add_I_nu_ne_zero; have hzm := S.zeta_sub_I_nu_ne_zero
  have hγm_star : star (caseBGammaMinus S.P t S.zeta) = (-I * zmC S / (S.P.ρ : ℂ)) * wpsC S t := by
    rw [caseBGammaMinus_def, S.discreteP_zeta, S.exp_alphaMinus_eq t,
      show I * zmC S / (S.P.ρ : ℂ) * (wpC S t * (zpC S / zmC S)) = I * zpC S / (S.P.ρ : ℂ) * wpC S t
        by field_simp [hρ, hzm]]
    simp only [star_mul, star_div₀, star_zp S, star_I_C, star_R_C, star_exp_phase]; ring
  refine ⟨div_ne_zero (neg_ne_zero.mpr hzp) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hν)), ?_, ?_,
    ?_, ?_⟩
  · dsimp only [solitonCaseBAdot]; rw [S.exp_I_theta]
    simp only [star_div₀, star_neg, star_zp S, star_mul, star_pow, star_ofNat, star_R_C]
    field_simp [hν, hzp]
  · rw [solitonPsiVec_zeta_eq, caseBGammaPlus_def, S.discreteP_zeta, vecTwo_smul,
      vecInvolution_vecTwo, vecTwo_smul, vecTwo_inj]
    simp only [star_mul, star_inv₀, star_div₀, star_zm S, star_neg, star_one, star_I_C, star_R_C,
      star_exp_neg_phase]; rw [exp_neg_phase_eq_inv]
    exact ⟨by field_simp [hρ, hD, Complex.exp_ne_zero]; ring_nf
              simp only [I_sq, I_pow4, rho_sq_C S]; ring,
      by field_simp [hρ, hD, Complex.exp_ne_zero]⟩
  · rw [solitonPhiVec_zeta_entries, hγm_star, vecTwo_smul, vecInvolution_vecTwo, vecTwo_smul,
      vecTwo_inj]
    simp only [star_mul, star_div₀, star_zp S, star_one, star_I_C, star_R_C, star_exp_phase]
    rw [exp_neg_phase_eq_inv]
    exact ⟨by field_simp [hρ, hD, Complex.exp_ne_zero],
      by field_simp [hρ, hD, Complex.exp_ne_zero]; ring_nf
         simp only [I_sq, I_pow4, rho_sq_C S]; ring⟩
  · rw [hγm_star, S.exp_I_theta]; dsimp only [solitonCaseBH]
    rw [vecInvolution_vecTwo, vecTwo_smul, vecTwo_inj]
    simp only [star_mul, star_inv₀, star_div₀, star_zp S, star_zm S, star_add, star_sub, star_neg,
      star_pow, star_ofNat, star_I_C, star_R_C, star_exp_phase]; rw [exp_neg_phase_eq_inv]
    exact ⟨by field_simp [hρ, hzp, hzm, hD, Complex.exp_ne_zero]; ring_nf,
      by field_simp [hρ, hzp, hzm, hD, Complex.exp_ne_zero]; ring_nf
         simp only [I_sq, I_pow3, I_pow4, I_pow5, rho_sq_C S]; ring⟩

private theorem solitonCaseB_G_props (S : SolitonParams) (x t : ℝ) :
    SatisfiesAdjointSpectralVecAt (solitonU S solitonCaseBGConst) (S.zeta : ℂ)
        (fun y ↦ solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst y t) x t ∧
      sigma3Pairing (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t)
        (solitonFB S solitonCaseBBetaConst solitonCaseBBConst x t) = 1 ∧
      wronskian (solitonPhiVec S solitonCaseBGConst (S.zeta : ℂ) x t)
        (solitonCaseBH S solitonCaseBGConst x t) =
        -(2 * discreteP S.P.ρ S.zeta * ((S.zeta : ℂ) - discreteP S.P.ρ S.zeta) / (S.P.ρ : ℂ) ^ 2) *
          (solitonScatteringData S solitonCaseBGConst).c 0 t ∧
      SatisfiesNLSWithSourceAt 1 (solitonU S solitonCaseBGConst)
        (fun _ ↦ solitonFB S solitonCaseBBetaConst solitonCaseBBConst)
        (fun _ ↦ solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst) x t := by
  have hρ := S.rho_ne_zero; have hν := S.nu_ne_zero
  have hD := solitonDenom_ne_zero S solitonCaseBGConst x t
  have hzp := S.zeta_add_I_nu_ne_zero; have hzm := S.zeta_sub_I_nu_ne_zero
  have hEpEm : E0C S solitonCaseBGConst t = EpC S x * EmC S solitonCaseBGConst x t := by
    symm; exact_mod_cast exp_pos_mul_neg_R S solitonCaseBGConst x t
  have hD_eq := solDenom_C S solitonCaseBGConst x t
  have hadj_G : SatisfiesAdjointSpectralVecAt (solitonU S solitonCaseBGConst) (S.zeta : ℂ)
      (fun y ↦ solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst y t) x t := by
    have hEp_d : HasDerivAt (fun y : ℝ ↦ EpC S y ^ 2) (2 * (S.ν : ℂ) * EpC S x ^ 2) x :=
      (((hasDerivAt_id x).const_mul S.ν).exp.ofReal_comp.pow 2).congr_deriv (by simp; ring)
    have hEm_d : HasDerivAt (fun y : ℝ ↦ EmC S solitonCaseBGConst y t ^ 2)
        (-2 * (S.ν : ℂ) * EmC S solitonCaseBGConst x t ^ 2) x :=
      ((((((hasDerivAt_id x).const_mul (-S.ν)).add_const (4 * S.zeta * S.ν * t)).sub_const
        (solitonCaseBGConst t)).exp.ofReal_comp.const_mul (S.c : ℂ)).pow 2).congr_deriv
        (by simp; ring)
    have hD_d : HasDerivAt (fun y : ℝ ↦ (solitonDenom S solitonCaseBGConst y t : ℂ))
        ((S.ν : ℂ) * (EpC S x - EmC S solitonCaseBGConst x t)) x := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_sub] using
        (hasDerivAt_solDenom_x S solitonCaseBGConst x t).ofReal_comp
    have hlin (b : ℂ) : HasDerivAt (fun y : ℝ ↦ (S.ν : ℂ) * I - 2 * (y : ℂ) * (S.zeta : ℂ) + b)
        (-2 * (S.zeta : ℂ)) x :=
      (((((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 : ℂ)).mul_const _).const_sub
        ((S.ν : ℂ) * I)).add_const b).congr_deriv (by simp)
    have h0_eq :
        (fun y : ℝ ↦ solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst y t 0) = fun y : ℝ ↦
        (wpC S t * ((-2 * I * (S.ν : ℂ) / (S.P.ρ : ℂ)) * ((S.ν : ℂ) * I - 2 * (y : ℂ) * (S.zeta : ℂ)
          + I) * E0C S solitonCaseBGConst t + (I * zmC S / (S.P.ρ : ℂ)) * EpC S y ^ 2 -
          (I * zpC S / (S.P.ρ : ℂ)) * EmC S solitonCaseBGConst y t ^ 2)) /
          (solitonDenom S solitonCaseBGConst y t : ℂ) :=
      funext fun y ↦ by rw [solitonCaseBG_eq, vecTwo_zero]; ring
    have h1_eq :
        (fun y : ℝ ↦ solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst y t 1) = fun y : ℝ ↦
        ((-2 * (S.ν : ℂ) / zpC S) * ((S.ν : ℂ) * I - 2 * (y : ℂ) * (S.zeta : ℂ) + (-I)) *
          E0C S solitonCaseBGConst t + EpC S y ^ 2 -
          (zmC S / zpC S) * EmC S solitonCaseBGConst y t ^ 2) /
          (solitonDenom S solitonCaseBGConst y t : ℂ) :=
      funext fun y ↦ by rw [solitonCaseBG_eq, vecTwo_one]; ring
    have hd0' :
        HasDerivAt (fun y : ℝ ↦ solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst y t 0)
          _ x :=
      (((((((hlin I).const_mul (-2 * I * (S.ν : ℂ) / (S.P.ρ : ℂ))).mul_const
        (E0C S solitonCaseBGConst t)).fun_add
        (hEp_d.const_mul (I * zmC S / (S.P.ρ : ℂ)))).fun_sub
        (hEm_d.const_mul (I * zpC S / (S.P.ρ : ℂ)))).const_mul (wpC S t)).div hD_d
        hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ congrFun h0_eq y)
    have hd1' :
        HasDerivAt (fun y : ℝ ↦ solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst y t 1)
          _ x :=
      ((((((hlin (-I)).const_mul (-2 * (S.ν : ℂ) / zpC S)).mul_const
        (E0C S solitonCaseBGConst t)).fun_add
        hEp_d).fun_sub (hEm_d.const_mul (zmC S / zpC S))).div hD_d hD).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ congrFun h1_eq y)
    have hu_eq : solitonU S solitonCaseBGConst x t = (S.P.ρ : ℂ) * wpC S t *
        ((EpC S x + (zpC S / zmC S) * EmC S solitonCaseBGConst x t) /
          (solitonDenom S solitonCaseBGConst x t : ℂ)) := by
      rw [solitonU_eq_q, solQ_def, Complex.ofReal_div, Complex.ofReal_mul]
      field_simp [hD, hzm]; rw [hD_eq]; ring_nf
    rw [satisfiesAdjointSpectralVecAt_iff]
    refine ⟨fun i ↦ by fin_cases i; exacts [hd0'.differentiableAt, hd1'.differentiableAt], ?_, ?_⟩
    · rw [hd0'.deriv, congrFun h0_eq x, congrFun h1_eq x, hu_eq, hEpEm]
      field_simp [hD, hρ, hzp, hzm]; rw [hD_eq]; ring_nf
      simp only [I_sq, I_pow3, I_pow4, I_pow5, rho_sq_C S]; ring
    · rw [hd1'.deriv, congrFun h0_eq x, congrFun h1_eq x, hu_eq, hEpEm]
      simp only [star_mul, star_div₀, star_add, star_zp S, star_zm S, star_R_C, star_exp_phase]
      rw [exp_neg_phase_eq_inv]
      field_simp [hD, hρ, hzp, zp_ne1 S, hzm, Complex.exp_ne_zero]; rw [hD_eq]; ring_nf
      simp only [I_sq, I_pow3]; ring
  have hwr_ψ :
      wronskian (solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x t)
        (solitonCaseBH S solitonCaseBGConst x t) =
      -(2 * discreteP S.P.ρ S.zeta * ((S.zeta : ℂ) - discreteP S.P.ρ S.zeta) /
        (S.P.ρ : ℂ) ^ 2) := by
    rw [solitonPsiVec_zeta_eq, S.discreteP_zeta]; dsimp only [solitonCaseBH]
    rw [vecTwo_smul, wronskian_apply, vecTwo_zero, vecTwo_one, vecTwo_zero, vecTwo_one,
      exp_neg_phase_eq_inv, hEpEm]
    field_simp [hρ, hzp, hD, Complex.exp_ne_zero]; rw [hD_eq]; ring_nf
    simp only [I_sq, I_pow3, I_pow4, I_pow5, rho_sq_C S]; ring
  refine ⟨hadj_G, ?_, ?_, ?_⟩
  · have h1 :
        sigma3Pairing (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t)
          (solitonFB S solitonCaseBBetaConst solitonCaseBBConst x t) =
        solitonCaseBAlpha S *
          wronskian (solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x t)
            (solitonCaseBH S solitonCaseBGConst x t) := by
      dsimp only [solitonCaseBG]; rw [solitonFB_eq_alpha_psi, ← solitonCaseBGConst_def]
      rw [show ∀ (c₁ c₂ : ℂ) (u v w : Fin 2 → ℂ), sigma3Pairing (c₁ • u + v) (c₂ • w) =
            c₁ * c₂ * sigma3Pairing u w + c₂ * sigma3Pairing v w from fun _ _ _ _ _ ↦ by
          simp only [sigma3Pairing_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
        sigma3Pairing_pauli1, sigma3Pairing_pauli1, solitonPhiVec_zeta_eq_c_smul_solitonPsiVec]
      simp only [wronskian_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, hwr_ψ]; dsimp only [solitonCaseBAlpha]; rw [S.discreteP_zeta]; field_simp [hρ, hν, hzm]
  · rw [solitonPhiVec_zeta_eq_c_smul_solitonPsiVec, wronskian_apply]
    rw [wronskian_apply] at hwr_ψ; simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination (solitonScatteringData S solitonCaseBGConst).c 0 t * hwr_ψ
  · rw [satisfiesNLSWithSourceAt_iff, nlsLHS_solitonU S x t (hasDerivAt_solitonCaseBGConst t),
      nlsSourceTerm_def, Finset.univ_unique, Finset.sum_singleton, solitonCaseBG_eq, solitonFB_def,
      ← solitonCaseBGConst_def, solitonCaseBBConst_apply]
    rw [vecTwo_smul]; simp only [vecTwo_zero, vecTwo_one, mul_one, Complex.ofReal_one,
      Complex.ofReal_ofNat, star_zp S, star_zm S, star_add, star_sub, star_mul, star_div₀,
      star_inv₀, star_neg, star_pow, star_ofNat, star_I_C, star_R_C, star_exp_neg_phase]
    field_simp [hρ, hν, hzp, zp_ne1 S, hzm, zm_ne1 S, hD, Complex.exp_ne_zero]; ring_nf
    simp only [I_sq, rho_sq_C S]; ring

private def solitonCaseBφCont (S : SolitonParams) (f : ℂ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (ξ : ℂ) (k : Fin 1 ⊕ Fin 1) (x t : ℝ) : Fin 2 → ℂ :=
  vecTwo
    (-sigma3Pairing (extSourceVec (fun _ ↦ solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst)
        k x t) (col0 (f ξ x t)) / (I * (ξ - (S.zeta : ℂ))))
    (-sigma3Pairing (extSourceVec (fun _ ↦ solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst)
        k x t) (col1 (f ξ x t)) / (I * (ξ - (S.zeta : ℂ))))

private theorem outerMatrix_φCont_eq (v w : Fin 2 → ℂ) (f : Matrix (Fin 2) (Fin 2) ℂ) (d : ℂ)
    (hd : d ≠ 0) :
    outerMatrix v (vecTwo (-sigma3Pairing w (col0 f) / (I * d))
        (-sigma3Pairing w (col1 f) / (I * d))) =
      ((I / d) • outerMatrix v w) * pauli3 * f := by
  ext i j
  simp only [outerMatrix_def, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    pauli3_eq_matrixTwo, sigma3Pairing_def, col0_zero, col0_one, col1_zero, col1_one]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, matrixTwo_zero_zero,
      matrixTwo_zero_one, matrixTwo_one_zero, matrixTwo_one_one, vecTwo_zero, vecTwo_one] <;>
    (field_simp [I_ne_zero, hd]; ring_nf; simp only [I_sq]; ring)

private theorem solitonCaseB_outerFG_lim (S : SolitonParams) (t : ℝ) (i j : Fin 2) :
    Tendsto (fun x ↦ (outerMatrix (solitonFB S solitonCaseBBetaConst solitonCaseBBConst x t)
        (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t) -
      solitonCaseBAlpha S • sourceAsympPlusMat S.P S.zeta t) i j) atTop (𝓝 0) ∧
    Tendsto (fun x ↦ (outerMatrix (solitonFB S solitonCaseBBetaConst solitonCaseBBConst x t)
        (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t) -
      (-solitonCaseBAlpha S) • sourceAsympMinusMat S.P S.zeta t) i j) atBot (𝓝 0) := by
  have hρ := S.rho_ne_zero; have hzp := S.zeta_add_I_nu_ne_zero; have hzm := S.zeta_sub_I_nu_ne_zero
  set α := solitonCaseBAlpha S
  obtain ⟨hq_top, hq_bot, hxq_top, hxq_bot⟩ := tendsto_solQ_C S solitonCaseBGConst t
  have hFG_q (x : ℝ) : outerMatrix (solitonFB S solitonCaseBBetaConst solitonCaseBBConst x t)
      (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t) =
      let q := qC S solitonCaseBGConst x t
      let p1 : ℂ := ((1 - solQ S solitonCaseBGConst x t : ℝ) : ℂ)
      let G0 : ℂ := wpC S t * (((-2 * I * (S.ν : ℂ) / (S.P.ρ : ℂ)) *
        ((S.ν : ℂ) * I - 2 * (x : ℂ) * (S.zeta : ℂ) + I)) * (p1 * q) +
        (I * zmC S / (S.P.ρ : ℂ)) * p1 ^ 2 - (I * zpC S / (S.P.ρ : ℂ)) * q ^ 2)
      let G1 : ℂ := ((-2 * (S.ν : ℂ) / zpC S) * ((S.ν : ℂ) * I - 2 * (x : ℂ) * (S.zeta : ℂ) - I)) *
        (p1 * q) + p1 ^ 2 - (zmC S / zpC S) * q ^ 2
      matrixTwo (α * (-I * zmC S / (S.P.ρ : ℂ) * wpsC S t) * G0)
        (α * (-I * zmC S / (S.P.ρ : ℂ) * wpsC S t) * G1) (α * G0) (α * G1) := by
    have hD := solitonDenom_ne_zero S solitonCaseBGConst x t
    have hp1 : ((1 - solQ S solitonCaseBGConst x t : ℝ) : ℂ) =
        EpC S x / (solitonDenom S solitonCaseBGConst x t : ℂ) := by
      rw [one_sub_solQ_eq]; push_cast; rfl
    rw [solitonFB_eq_alpha_psi, solitonPsiVec_zeta_eq, solitonCaseBG_eq, smul_smul, vecTwo_smul,
      outerMatrix_def, matrixTwo_inj]
    dsimp only [α]; rw [hp1]
    simp only [vecTwo_zero, vecTwo_one, mul_one, solQ_def, Complex.ofReal_div, Complex.ofReal_mul,
      show E0C S solitonCaseBGConst t = EpC S x * EmC S solitonCaseBGConst x t by
        symm; exact_mod_cast exp_pos_mul_neg_R S solitonCaseBGConst x t]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hρ, hzp, hD]
  have hpoly {l : Filter ℝ} {u v : ℝ → ℂ} (hu : Tendsto u l (𝓝 1)) (hv : Tendsto v l (𝓝 0))
      (hxv : Tendsto (fun x : ℝ ↦ (x : ℂ) * v x) l (𝓝 0)) (a b c d : ℂ) :
      Tendsto (fun x : ℝ ↦ (a + b * (x : ℂ)) * (u x * v x) + c * u x ^ 2 + d * v x ^ 2 - c)
        l (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ a * (u x * v x) + b * (u x * ((x : ℂ) * v x))) l (𝓝 0) := by
      simpa only [mul_zero, add_zero] using ((tendsto_const_nhds (x := a)).mul (hu.mul hv)).add
        ((tendsto_const_nhds (x := b)).mul (hu.mul hxv))
    have h2 : Tendsto (fun x : ℝ ↦ c * u x ^ 2 + d * v x ^ 2 - c) l (𝓝 0) := by
      convert (((tendsto_const_nhds (x := c)).mul (hu.pow 2)).add
        ((tendsto_const_nhds (x := d)).mul (hv.pow 2))).sub (tendsto_const_nhds (x := c)) using 1
      ring_nf
    simpa only [add_zero] using (h1.add h2).congr fun x ↦ by ring
  have h1mT : Tendsto (fun x : ℝ ↦ ((1 - solQ S solitonCaseBGConst x t : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℂ))).sub hq_top
  have h1mB : Tendsto (fun x : ℝ ↦ qC S solitonCaseBGConst x t) atBot (𝓝 1) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, sub_zero, sub_sub_cancel] using
      (tendsto_const_nhds (x := (1 : ℂ))).sub hq_bot
  have hG0T := hpoly h1mT hq_top hxq_top ((-2 * I * (S.ν : ℂ) / (S.P.ρ : ℂ)) * ((S.ν : ℂ) * I + I))
    ((-2 * I * (S.ν : ℂ) / (S.P.ρ : ℂ)) * (-2 * (S.zeta : ℂ)))
    (I * zmC S / (S.P.ρ : ℂ)) (-(I * zpC S / (S.P.ρ : ℂ)))
  have hG1T := hpoly h1mT hq_top hxq_top ((-2 * (S.ν : ℂ) / zpC S) * ((S.ν : ℂ) * I - I))
    ((-2 * (S.ν : ℂ) / zpC S) * (-2 * (S.zeta : ℂ))) 1 (-(zmC S / zpC S))
  have hG0B := hpoly h1mB hq_bot hxq_bot ((-2 * I * (S.ν : ℂ) / (S.P.ρ : ℂ)) * ((S.ν : ℂ) * I + I))
    ((-2 * I * (S.ν : ℂ) / (S.P.ρ : ℂ)) * (-2 * (S.zeta : ℂ)))
    (-(I * zpC S / (S.P.ρ : ℂ))) (I * zmC S / (S.P.ρ : ℂ))
  have hG1B := hpoly h1mB hq_bot hxq_bot ((-2 * (S.ν : ℂ) / zpC S) * ((S.ν : ℂ) * I - I))
    ((-2 * (S.ν : ℂ) / zpC S) * (-2 * (S.zeta : ℂ))) (-(zmC S / zpC S)) 1
  have hcm {l : Filter ℝ} {f : ℝ → ℂ} (c : ℂ) (hf : Tendsto f l (𝓝 0)) :
      Tendsto (fun x ↦ c * f x) l (𝓝 0) := by simpa only [mul_zero] using tendsto_const_nhds.mul hf
  constructor
  · simp_rw [hFG_q, sourceAsympPlusMat_def, S.discreteP_zeta, star_exp_phase, matrixTwo_smul,
      matrixTwo_sub]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, matrixTwo_zero_zero,
      matrixTwo_zero_one, matrixTwo_one_zero, matrixTwo_one_one, smul_eq_mul]
    · exact (hcm (α * (-I * zmC S / (S.P.ρ : ℂ) * wpsC S t) * wpC S t) hG0T).congr fun x ↦ by
        rw [exp_neg_phase_eq_inv]; field_simp [hρ, Complex.exp_ne_zero]; ring_nf
        simp only [I_sq, I_pow3]; ring
    · exact (hcm (α * (-I * zmC S / (S.P.ρ : ℂ) * wpsC S t)) hG1T).congr fun x ↦ by ring
    · exact (hcm (α * wpC S t) hG0T).congr fun x ↦ by ring
    · exact (hcm α hG1T).congr fun x ↦ by ring
  · simp_rw [hFG_q, sourceAsympMinusMat_def, S.discreteP_zeta, star_exp_phase,
      S.exp_neg_alphaMinus_eq t, S.exp_alphaMinus_eq t, matrixTwo_smul, matrixTwo_sub]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, matrixTwo_zero_zero,
      matrixTwo_zero_one, matrixTwo_one_zero, matrixTwo_one_one, smul_eq_mul]
    · exact (hcm (α * (-I * zmC S / (S.P.ρ : ℂ) * wpsC S t) * wpC S t) hG0B).congr fun x ↦ by
        rw [exp_neg_phase_eq_inv]; field_simp [hρ, Complex.exp_ne_zero]; ring_nf
        simp only [I_sq, I_pow3, I_pow4, rho_sq_C S]; ring
    · exact (hcm (α * (-I * zmC S / (S.P.ρ : ℂ) * wpsC S t)) hG1B).congr fun x ↦ by
        field_simp [hρ, hzp]; ring
    · exact (hcm (α * wpC S t) hG0B).congr fun x ↦ by field_simp [hρ, hzm]; ring
    · exact (hcm α hG1B).congr fun x ↦ by
        field_simp [hρ, hzp, zp_ne1 S]; ring_nf; simp only [I_sq, I_pow3, rho_sq_C S]; ring

private theorem solitonCaseB_hsrc_asymp (S : SolitonParams) {ξ : ℝ}
    (hξ : ξ ∈ Set.Iio (-S.P.ρ) ∪ Set.Ioi S.P.ρ) (t : ℝ) (i j : Fin 2) :
    let F := solitonFB S solitonCaseBBetaConst solitonCaseBBConst
    let φM := solitonCaseBφCont S (solitonFMinus S solitonCaseBGConst)
    let φP := solitonCaseBφCont S (solitonFPlus S solitonCaseBGConst)
    let p : ℝ := spectralP S.P.ρ ξ; let α := solitonCaseBAlpha S
    Tendsto (fun x ↦ (outerMatrix (F x t) (φM (ξ : ℂ) (Sum.inl 0) x t) -
      ((-I * α / ((ξ : ℂ) - (S.zeta : ℂ))) • sourceAsympMinusMat S.P S.zeta t) * pauli3 *
        S.P.jostModelMinus (ξ : ℂ) (p : ℂ) x t) i j) atBot (𝓝 0) ∧
    Tendsto (fun x ↦ (outerMatrix (vecInvolution (F x t)) (φM (ξ : ℂ) (Sum.inr 0) x t) -
      ((-I * star α / ((ξ : ℂ) - (S.zeta : ℂ))) • sourceAsympMinusConjMat S.P S.zeta t) * pauli3 *
        S.P.jostModelMinus (ξ : ℂ) (p : ℂ) x t) i j) atBot (𝓝 0) ∧
    Tendsto (fun x ↦ (outerMatrix (F x t) (φP (ξ : ℂ) (Sum.inl 0) x t) -
      ((I * α / ((ξ : ℂ) - (S.zeta : ℂ))) • sourceAsympPlusMat S.P S.zeta t) * pauli3 *
        S.P.jostModelPlus (ξ : ℂ) (p : ℂ) x t) i j) atTop (𝓝 0) ∧
    Tendsto (fun x ↦ (outerMatrix (vecInvolution (F x t)) (φP (ξ : ℂ) (Sum.inr 0) x t) -
      ((I * star α / ((ξ : ℂ) - (S.zeta : ℂ))) • sourceAsympPlusConjMat S.P S.zeta t) * pauli3 *
        S.P.jostModelPlus (ξ : ℂ) (p : ℂ) x t) i j) atTop (𝓝 0) := by
  intro F φM φP p α
  have hξc : ξ ∈ continuousSpectrum S.P.ρ :=
    mem_continuousSpectrum_iff.mpr (hξ.imp le_of_lt le_of_lt)
  have hd : (ξ : ℂ) - (S.zeta : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]; rcases hξ with hL | hR
    · linarith [Set.mem_Iio.mp hL, S.zeta_pos, S.P.hρ]
    · linarith [Set.mem_Ioi.mp hR, S.zeta_lt_rho]
  have hinv_lim {l : Filter ℝ} {L₁ L₂ : Matrix (Fin 2) (Fin 2) ℂ}
      (hL : ∀ a b, Tendsto (fun x ↦
        (outerMatrix (F x t) (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t) - L₁)
          a b) l (𝓝 0))
      (hswap : L₂ = matrixTwo (star (L₁ 1 1)) (star (L₁ 1 0)) (star (L₁ 0 1)) (star (L₁ 0 0)))
      (a b : Fin 2) :
      Tendsto (fun x ↦ (outerMatrix (vecInvolution (F x t))
        (vecInvolution (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t)) - L₂) a b)
        l (𝓝 0) := by
    have hstar {u : ℝ → ℂ} (hu : Tendsto u l (𝓝 0)) : Tendsto (fun x ↦ star (u x)) l (𝓝 0) := by
      simpa only [Function.comp_def, map_zero, Complex.conjCLE_apply, ← Complex.star_def] using
        (Complex.conjCLE.continuous.continuousAt.tendsto).comp hu
    rw [show (fun x ↦ (outerMatrix (vecInvolution (F x t))
          (vecInvolution (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t)) - L₂)
            a b) = fun x ↦
        (matrixTwo
          (star ((outerMatrix (F x t)
            (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t) - L₁) 1 1))
          (star ((outerMatrix (F x t)
            (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t) - L₁) 1 0))
          (star ((outerMatrix (F x t)
            (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t) - L₁) 0 1))
          (star ((outerMatrix (F x t)
            (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t) - L₁) 0 0))) a b from
      funext fun x ↦ by rw [hswap]; fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, outerMatrix_def, vecInvolution_zero,
          vecInvolution_one, matrixTwo_zero_zero, matrixTwo_zero_one, matrixTwo_one_zero,
          matrixTwo_one_one, star_sub, star_mul] <;> ring]
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, matrixTwo_zero_zero,
      matrixTwo_zero_one, matrixTwo_one_zero, matrixTwo_one_one] <;> exact hstar (hL _ _)
  have hprod {l : Filter ℝ} {αB : ℝ} {A f : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
      {L : Matrix (Fin 2) (Fin 2) ℂ} (hA : ∀ a b, Tendsto (fun x ↦ (A x - L) a b) l (𝓝 0))
      (hf : ∀ a b, Tendsto (fun x ↦
        (f x - jostModelMatrix S.P.ρ αB (ξ : ℂ) (p : ℂ) x t) a b) l (𝓝 0)) :
      Tendsto (fun x ↦ (((I / ((ξ : ℂ) - (S.zeta : ℂ))) • A x) * pauli3 * f x -
        ((I / ((ξ : ℂ) - (S.zeta : ℂ))) • L) * pauli3 *
          jostModelMatrix S.P.ρ αB (ξ : ℂ) (p : ℂ) x t) i j) l (𝓝 0) :=
    tendsto_matMul_sub_zero (fun a b ↦ by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two]
      have h (k : Fin 2) : Tendsto (fun x ↦
          (I / ((ξ : ℂ) - (S.zeta : ℂ))) * (A x - L) a k * pauli3 k b) l (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using
          (tendsto_const_nhds.mul (hA a k)).mul tendsto_const_nhds
      simpa only [add_zero] using ((h 0).add (h 1)).congr fun x ↦ by
        simp only [Matrix.sub_apply]; ring) hf
      (fun x a b ↦ norm_jostModelMatrix_le_of_real S.P.ρ αB ξ p x t a b) i j
  have hM_lim (a b) := by
    simpa only [BoundaryParams.jostModelMinus_def] using
      (soliton_cont_model_and_deriv_lim S hξc t a b).1
  have hP_lim (a b) := by
    simpa only [BoundaryParams.jostModelPlus_def] using
      (soliton_cont_model_and_deriv_lim S hξc t a b).2.1
  have hswapP : star α • sourceAsympPlusConjMat S.P S.zeta t =
      matrixTwo (star ((α • sourceAsympPlusMat S.P S.zeta t) 1 1))
        (star ((α • sourceAsympPlusMat S.P S.zeta t) 1 0))
        (star ((α • sourceAsympPlusMat S.P S.zeta t) 0 1))
        (star ((α • sourceAsympPlusMat S.P S.zeta t) 0 0)) := by
    simp_rw [sourceAsympPlusMat_def, sourceAsympPlusConjMat_def, S.discreteP_zeta, matrixTwo_smul]
    rw [matrixTwo_inj]; simp only [matrixTwo_zero_zero, matrixTwo_zero_one, matrixTwo_one_zero,
      matrixTwo_one_one, smul_eq_mul, star_zm S, star_mul, star_div₀, star_pow, star_neg, star_one,
      star_star, star_I_C, star_R_C]; exact ⟨by ring, by ring, by ring, by ring⟩
  have hswapM : (-star α) • sourceAsympMinusConjMat S.P S.zeta t =
      matrixTwo (star (((-α) • sourceAsympMinusMat S.P S.zeta t) 1 1))
        (star (((-α) • sourceAsympMinusMat S.P S.zeta t) 1 0))
        (star (((-α) • sourceAsympMinusMat S.P S.zeta t) 0 1))
        (star (((-α) • sourceAsympMinusMat S.P S.zeta t) 0 0)) := by
    simp_rw [sourceAsympMinusMat_def, sourceAsympMinusConjMat_def, S.discreteP_zeta, matrixTwo_smul]
    rw [matrixTwo_inj]; simp only [matrixTwo_zero_zero, matrixTwo_zero_one, matrixTwo_one_zero,
      matrixTwo_one_one, smul_eq_mul, star_zm S, star_mul, star_div₀, star_pow, star_neg, star_one,
      star_star, star_I_C, star_R_C]; exact ⟨by ring, by ring, by ring, by ring⟩
  refine ⟨(hprod (fun a b ↦ (solitonCaseB_outerFG_lim S t a b).2) hM_lim).congr fun x ↦ ?_,
    (hprod (hinv_lim (fun a b ↦ (solitonCaseB_outerFG_lim S t a b).2) hswapM) hM_lim).congr
      fun x ↦ ?_,
    (hprod (fun a b ↦ (solitonCaseB_outerFG_lim S t a b).1) hP_lim).congr fun x ↦ ?_,
    (hprod (hinv_lim (fun a b ↦ (solitonCaseB_outerFG_lim S t a b).1) hswapP) hP_lim).congr
      fun x ↦ ?_⟩
  · dsimp only [φM, solitonCaseBφCont, F, α]; rw [extSourceVec_inl, outerMatrix_φCont_eq _ _ _ _ hd,
      smul_smul, BoundaryParams.jostModelMinus_def, div_mul_eq_mul_div, mul_neg, neg_mul]
  · dsimp only [φM, solitonCaseBφCont, F, α]; rw [extSourceVec_inr, outerMatrix_φCont_eq _ _ _ _ hd,
      smul_smul, BoundaryParams.jostModelMinus_def, div_mul_eq_mul_div, mul_neg, neg_mul]
  · dsimp only [φP, solitonCaseBφCont, F, α]; rw [extSourceVec_inl, outerMatrix_φCont_eq _ _ _ _ hd,
      smul_smul, BoundaryParams.jostModelPlus_def, div_mul_eq_mul_div]
  · dsimp only [φP, solitonCaseBφCont, F, α]; rw [extSourceVec_inr, outerMatrix_φCont_eq _ _ _ _ hd,
      smul_smul, BoundaryParams.jostModelPlus_def, div_mul_eq_mul_div]

/-! ### Section 2: Discrete auxiliaries, exact Lax identities, and main non-vacuity theorems -/

private def solitonCaseBφ2Plus (S : SolitonParams) (k : Fin 1 ⊕ Fin 1) (x t : ℝ) : ℂ :=
  let base : ℂ := (2 * (S.ν : ℂ) * I / zpC S) * qC S solitonCaseBGConst x t +
    (2 * (S.zeta : ℂ) / zpC S) * (x : ℂ) * (1 - 2 * qC S solitonCaseBGConst x t)
  Sum.elim (fun _ ↦ base) (fun _ ↦ (caseBGammaPlus S.P t S.zeta)⁻¹ * star base) k

private def solitonCaseBφ1Minus (S : SolitonParams) (k : Fin 1 ⊕ Fin 1) (x t : ℝ) : ℂ :=
  let c₁ : ℂ := (solitonScatteringData S solitonCaseBGConst).c 0 t
  Sum.elim (fun _ ↦ c₁ * solitonCaseBφ2Plus S (Sum.inl 0) x t - (2 * (S.ν : ℂ) * I / zpC S) * c₁)
    (fun _ ↦ c₁ * solitonCaseBφ2Plus S (Sum.inr 0) x t -
      (2 * (S.ν : ℂ) * (-I) / zmC S) * (caseBGammaPlus S.P t S.zeta)⁻¹ * c₁) k

private theorem solitonCaseB_hφ12 (S : SolitonParams) (x t : ℝ) :
    (∀ k : Fin 1 ⊕ Fin 1,
      HasDerivAt (fun y ↦ solitonCaseBφ1Minus S k y t)
        (vecDot (extSourceVec (fun _ ↦ solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst)
          k x t) (solitonPhiVec S solitonCaseBGConst (S.zeta : ℂ) x t)) x ∧
      HasDerivAt (fun y ↦ solitonCaseBφ2Plus S k y t)
        (vecDot (extSourceVec (fun _ ↦ solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst)
          k x t) (solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x t)) x) ∧
    solitonCaseBφ1Minus S (Sum.inl 0) x t -
        (solitonScatteringData S solitonCaseBGConst).c 0 t * solitonCaseBφ2Plus S (Sum.inl 0) x t =
      I * solitonCaseBAdot S *
        sigma3Pairing (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t)
          (solitonCaseBH S solitonCaseBGConst x t) ∧
    solitonCaseBφ1Minus S (Sum.inr 0) x t -
        (solitonScatteringData S solitonCaseBGConst).c 0 t * solitonCaseBφ2Plus S (Sum.inr 0) x t =
      I * solitonCaseBAdot S *
        sigma3Pairing (vecInvolution (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t))
          (solitonCaseBH S solitonCaseBGConst x t) := by
  have hρ := S.rho_ne_zero; have hD := solitonDenom_ne_zero S solitonCaseBGConst x t
  have hzp := S.zeta_add_I_nu_ne_zero; have hzm := S.zeta_sub_I_nu_ne_zero
  obtain ⟨hadot0, hadot_s, hinv_ψ, hinv_φ, hinv_h⟩ :=
    solitonCaseB_involution_props S solitonCaseBGConst x t
  have hγp_mul : caseBGammaPlus S.P t S.zeta * star (caseBGammaPlus S.P t S.zeta) = 1 := by
    rw [caseBGammaPlus_def, S.discreteP_zeta, star_mul, star_div₀, star_mul, star_zp S, star_I_C,
      star_R_C, star_exp_phase, exp_neg_phase_eq_inv]
    field_simp [hρ, Complex.exp_ne_zero]; ring_nf; simp only [I_sq, I_pow4, rho_sq_C S]; ring
  have hγp_inv := inv_eq_of_mul_eq_one_right hγp_mul
  have hd_inl : HasDerivAt (fun y ↦ solitonCaseBφ2Plus S (Sum.inl 0) y t)
      (vecDot (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t)
        (solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x t)) x := by
    have hq := hasDerivAt_solQ_x_C S solitonCaseBGConst x t
    refine (((hq.const_mul _).fun_add
      (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul _).fun_mul
        ((hq.const_mul 2).const_sub 1)))).congr_deriv ?_
    rw [solitonCaseBG_eq, solitonPsiVec_zeta_eq, vecTwo_smul, vecDot_vecTwo, solQ_def,
      Complex.ofReal_div, Complex.ofReal_mul, exp_neg_phase_eq_inv,
      show E0C S solitonCaseBGConst t = EpC S x * EmC S solitonCaseBGConst x t by
        symm; exact_mod_cast exp_pos_mul_neg_R S solitonCaseBGConst x t]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
    field_simp [hρ, hzp, zp_ne1 S, hD, Complex.exp_ne_zero]; rw [solDenom_C]; ring_nf
    simp only [I_sq, I_pow3, I_pow4, I_pow5, rho_sq_C S]; ring
  have hd_inr : HasDerivAt (fun y ↦ solitonCaseBφ2Plus S (Sum.inr 0) y t)
      (vecDot (vecInvolution (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t))
        (solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x t)) x := by
    refine ((hasDerivAt_star_C hd_inl).const_mul (caseBGammaPlus S.P t S.zeta)⁻¹).congr_deriv ?_
    rw [hγp_inv, vecDot_def, vecDot_def, star_add, star_mul, star_mul, vecInvolution_zero,
      vecInvolution_one]
    have h0 := congrFun hinv_ψ 0; have h1 := congrFun hinv_ψ 1
    rw [vecInvolution_zero, Pi.smul_apply, smul_eq_mul] at h0
    rw [vecInvolution_one, Pi.smul_apply, smul_eq_mul] at h1; rw [h0, h1]
    linear_combination (star (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t 0) *
      solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x t 1 +
      star (solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t 1) *
      solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x t 0) * hγp_mul
  have hwr_φ := (solitonCaseB_G_props S x t).2.2.1
  have hwr_self (v : Fin 2 → ℂ) : wronskian v v = 0 := by rw [wronskian_apply]; ring
  have hadd_s3 (u v w : Fin 2 → ℂ) :
      sigma3Pairing (u + v) w = sigma3Pairing u w + sigma3Pairing v w := by
    simp only [sigma3Pairing_def, Pi.add_apply]; ring
  have hsl_s3 (c : ℂ) (u v : Fin 2 → ℂ) : sigma3Pairing (c • u) v = c * sigma3Pairing u v := by
    simp only [sigma3Pairing_def, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · rcases k with m | m <;> fin_cases m
    · rw [extSourceVec_inl]
      exact ⟨((hd_inl.const_mul _).sub_const _).congr_deriv (by
        rw [solitonPhiVec_zeta_eq_c_smul_solitonPsiVec, vecDot_def, vecDot_def]
        simp only [Pi.smul_apply, smul_eq_mul]; ring), hd_inl⟩
    · rw [extSourceVec_inr]
      exact ⟨((hd_inr.const_mul _).sub_const _).congr_deriv (by
        rw [solitonPhiVec_zeta_eq_c_smul_solitonPsiVec, vecDot_def, vecDot_def]
        simp only [Pi.smul_apply, smul_eq_mul]; ring), hd_inr⟩
  · dsimp only [solitonCaseBφ1Minus, Sum.elim_inl]
    rw [show ∀ a b : ℂ, a - b - a = -b by intros; ring]
    change _ = I * solitonCaseBAdot S * sigma3Pairing ((solitonCaseBBetaConst t /
      solitonCaseBAdot S) • (pauli1 *ᵥ solitonPhiVec S
      (solitonGB solitonCaseBBetaConst solitonCaseBBConst) (S.zeta : ℂ) x t) +
      pauli1 *ᵥ solitonCaseBH S (solitonGB solitonCaseBBetaConst solitonCaseBBConst) x t) _
    rw [← solitonCaseBGConst_def, hadd_s3, hsl_s3, sigma3Pairing_pauli1, sigma3Pairing_pauli1,
      hwr_φ, hwr_self, neg_zero, add_zero, S.discreteP_zeta, solitonCaseBBetaConst_apply]
    field_simp [hadot0, hρ, hzp, zp_ne1 S]; ring_nf; simp only [I_sq, I_pow4, rho_sq_C S]; ring
  · dsimp only [solitonCaseBφ1Minus, Sum.elim_inr]
    rw [show ∀ a b : ℂ, a - b - a = -b by intros; ring]
    have hG_eq : solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst x t =
        (solitonCaseBBetaConst t / solitonCaseBAdot S) •
        (pauli1 *ᵥ solitonPhiVec S solitonCaseBGConst (S.zeta : ℂ) x t) +
        pauli1 *ᵥ solitonCaseBH S solitonCaseBGConst x t := by
      dsimp only [solitonCaseBG]; rw [← solitonCaseBGConst_def]
    rw [vecInvolution_G_caseB hG_eq, hinv_φ, hinv_h, hadd_s3, hsl_s3, mulVec_smul, mulVec_smul,
      hsl_s3, hsl_s3, sigma3Pairing_pauli1, sigma3Pairing_pauli1, hwr_φ, hwr_self, neg_zero,
      mul_zero, add_zero, hadot_s, S.exp_I_theta, hγp_inv, S.discreteP_zeta,
      show star (caseBGammaMinus S.P t S.zeta) = star (caseBGammaPlus S.P t S.zeta) by
        rw [caseBGammaMinus_def, caseBGammaPlus_def, S.discreteP_zeta, S.exp_alphaMinus_eq t]
        congr 1; field_simp [hρ, hzm],
      solitonCaseBBetaConst_apply, star_I_C]
    field_simp [hadot0, hρ, hzp, hzm]; ring_nf; simp only [I_sq, I_pow4, rho_sq_C S]; ring

private theorem solitonCaseB_hdisc_lim (S : SolitonParams) (t : ℝ) (i : Fin 2) :
    Tendsto (fun x : ℝ ↦ Complex.exp (I * discreteP S.P.ρ S.zeta * (x : ℂ)) *
      (solitonPhiVec S solitonCaseBGConst (S.zeta : ℂ) x t i -
        col0 (S.P.jostModelMinus (S.zeta : ℂ) (discreteP S.P.ρ S.zeta) x t) i)) atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ Complex.exp (-I * discreteP S.P.ρ S.zeta * (x : ℂ)) *
      (solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x t i -
        col1 (S.P.jostModelPlus (S.zeta : ℂ) (discreteP S.P.ρ S.zeta) x t) i)) atTop (𝓝 0) := by
  have hρ := S.rho_ne_zero; have hzm := S.zeta_sub_I_nu_ne_zero
  obtain ⟨hq_top, hq_bot, _, _⟩ := tendsto_solQ_C S solitonCaseBGConst t
  have hexp_p (x : ℝ) : Complex.exp (I * discreteP S.P.ρ S.zeta * (x : ℂ)) *
      (E0C S solitonCaseBGConst t / (solitonDenom S solitonCaseBGConst x t : ℂ)) =
      qC S solitonCaseBGConst x t := by
    rw [S.discreteP_zeta, solQ_def, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_exp, mul_div_assoc', mul_left_comm, ← Complex.exp_add]
    congr 2; congr 1; push_cast; linear_combination (S.ν : ℂ) * (x : ℂ) * I_mul_I
  have hexp_m (x : ℝ) : Complex.exp (-I * discreteP S.P.ρ S.zeta * (x : ℂ)) *
      (solitonDenom S solitonCaseBGConst x t : ℂ)⁻¹ =
      ((1 - solQ S solitonCaseBGConst x t : ℝ) : ℂ) := by
    rw [S.discreteP_zeta, one_sub_solQ_eq, Complex.ofReal_div, Complex.ofReal_exp, div_eq_mul_inv]
    congr 1; congr 1; push_cast; linear_combination -(S.ν : ℂ) * (x : ℂ) * I_mul_I
  have hexp_pm (x : ℝ) : Complex.exp (I * discreteP S.P.ρ S.zeta * (x : ℂ)) *
      Complex.exp (-I * discreteP S.P.ρ S.zeta * (x : ℂ)) = 1 := by
    rw [← Complex.exp_add, show I * discreteP S.P.ρ S.zeta * (x : ℂ) +
      -I * discreteP S.P.ρ S.zeta * (x : ℂ) = 0 by ring, Complex.exp_zero]
  constructor
  · refine Tendsto.congr (fun x ↦ ?_) (show Tendsto (fun x : ℝ ↦
        -((1 - solQ S solitonCaseBGConst x t : ℝ) : ℂ) *
          vecTwo 1 ((I * zpC S / (S.P.ρ : ℂ)) * wpC S t) i)
        atBot (𝓝 0) by simpa only [neg_zero, zero_mul] using hq_bot.neg.mul tendsto_const_nhds)
    symm; rw [solitonPhiVec_zeta_entries, BoundaryParams.jostModelMinus_def, jostModelMatrix_def,
      matrixTwo_mul, S.exp_alphaMinus_eq t, S.discreteP_zeta]
    have h1 := hexp_p x; have h2 := hexp_pm x; rw [S.discreteP_zeta] at h1 h2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, col0_zero, col0_one, Pi.smul_apply,
      smul_eq_mul, matrixTwo_zero_zero, matrixTwo_one_zero, vecTwo_zero, vecTwo_one, mul_zero,
      add_zero, one_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_one]
    · linear_combination h1 - h2
    · rw [show I * zmC S / (S.P.ρ : ℂ) * (wpC S t * (zpC S / zmC S)) =
        I * zpC S / (S.P.ρ : ℂ) * wpC S t by field_simp [hρ, hzm]]
      linear_combination (I * zpC S / (S.P.ρ : ℂ) * wpC S t) * (h1 - h2)
  · refine Tendsto.congr (fun x ↦ ?_) (show Tendsto (fun x : ℝ ↦
        -qC S solitonCaseBGConst x t * vecTwo (-I * zmC S / (S.P.ρ : ℂ) * wpsC S t) 1 i)
        atTop (𝓝 0) by simpa only [neg_zero, zero_mul] using hq_top.neg.mul tendsto_const_nhds)
    symm; rw [solitonPsiVec_zeta_eq, BoundaryParams.jostModelPlus_def, jostModelMatrix_def,
      matrixTwo_mul, S.discreteP_zeta]
    have h1 := hexp_m x; have h2 := hexp_pm x; rw [S.discreteP_zeta] at h1 h2
    simp only [Complex.ofReal_sub, Complex.ofReal_one] at h1
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, col1_zero, col1_one, Pi.smul_apply,
      smul_eq_mul, matrixTwo_zero_one, matrixTwo_one_one, vecTwo_zero, vecTwo_one, mul_zero,
      zero_add, one_mul, mul_one]
    · linear_combination (-I * zmC S / (S.P.ρ : ℂ) * wpsC S t) * (h1 - h2)
    · linear_combination h1 - h2

private theorem solitonCaseB_lax_exact (S : SolitonParams) (x t : ℝ) :
    laxEvolutionVec 1 (solitonU S solitonCaseBGConst) (S.zeta : ℂ)
        (fun _ ↦ solitonFB S solitonCaseBBetaConst solitonCaseBBConst)
        (solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ)) (solitonCaseBφ2Plus S) x t =
      (I * (S.P.ρ : ℂ) ^ 2 + 2 * I * (S.zeta : ℂ) * discreteP S.P.ρ S.zeta) •
        solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x t ∧
    laxEvolutionVec 1 (solitonU S solitonCaseBGConst) (S.zeta : ℂ)
        (fun _ ↦ solitonFB S solitonCaseBBetaConst solitonCaseBBConst)
        (solitonPhiVec S solitonCaseBGConst (S.zeta : ℂ)) (solitonCaseBφ1Minus S) x t =
      (-I * (S.P.ρ : ℂ) ^ 2 - 2 * I * (S.zeta : ℂ) * discreteP S.P.ρ S.zeta) •
        solitonPhiVec S solitonCaseBGConst (S.zeta : ℂ) x t := by
  have hρ := S.rho_ne_zero; have hν := S.nu_ne_zero
  have hD := solitonDenom_ne_zero S solitonCaseBGConst x t
  have hzp := S.zeta_add_I_nu_ne_zero; have hzm := S.zeta_sub_I_nu_ne_zero
  obtain ⟨hadot0, hadot_s, hinv_ψ, hinv_φ, hinv_h⟩ :=
    solitonCaseB_involution_props S solitonCaseBGConst x t
  have hF_eq := solitonFB_eq_alpha_psi S x t
  have hsrc_sum : ∑ k : Fin 1 ⊕ Fin 1,
      solitonCaseBφ2Plus S k x t •
        extSourceVec (fun _ ↦ solitonFB S solitonCaseBBetaConst solitonCaseBBConst) k x t =
      (-2 * qC S solitonCaseBGConst x t) • solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x t := by
    rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton,
      extSourceVec_inl, extSourceVec_inr, hF_eq, vecInvolution_propor rfl, hinv_ψ, smul_smul,
      smul_smul, smul_smul, ← add_smul]
    congr 1; dsimp only [solitonCaseBφ2Plus, Sum.elim_inl, Sum.elim_inr]
    have hγne : caseBGammaPlus S.P t S.zeta ≠ 0 := by
      rw [caseBGammaPlus_def, S.discreteP_zeta]
      exact mul_ne_zero (div_ne_zero (mul_ne_zero I_ne_zero hzp) hρ) (Complex.exp_ne_zero _)
    rw [star_solitonCaseBAlpha]; dsimp only [solitonCaseBAlpha]; rw [S.discreteP_zeta]
    simp only [star_zp S, star_add, star_mul, star_div₀, star_sub, star_one, star_ofNat, star_I_C,
      star_R_C]
    field_simp [hγne, hρ, hν, hzp, hzm]; ring_nf; simp only [I_sq, mul_neg_one, neg_neg]
    rw [add_comm ((S.ν : ℂ) ^ 2), ← rho_sq_C S]; field_simp [hρ]
  have hux : deriv (fun y ↦ solitonU S solitonCaseBGConst y t) x = (S.P.ρ : ℂ) * wpC S t *
      ((-4 * I * (S.ν : ℂ) ^ 2 / zmC S) * (1 - qC S solitonCaseBGConst x t) *
        qC S solitonCaseBGConst x t) := by
    rw [show (fun y ↦ solitonU S solitonCaseBGConst y t) = fun y ↦ (S.P.ρ : ℂ) * wpC S t *
        (1 + (2 * I * (S.ν : ℂ) / zmC S) * qC S solitonCaseBGConst y t) from
      funext fun y ↦ solitonU_eq_q S solitonCaseBGConst y t]
    exact ((((hasDerivAt_solQ_x_C S solitonCaseBGConst x t).const_mul _).const_add 1).const_mul
      _).deriv.trans (by ring)
  have hD_t : HasDerivAt (fun s : ℝ ↦ (solitonDenom S solitonCaseBGConst x s : ℂ)⁻¹)
      (-(4 * (S.zeta : ℂ) * (S.ν : ℂ) - 2) * qC S solitonCaseBGConst x t *
        (solitonDenom S solitonCaseBGConst x t : ℂ)⁻¹) t := by
    have hnum := ((((hasDerivAt_id t).const_mul (4 * S.zeta * S.ν)).const_add
      (-S.ν * x)).fun_sub (hasDerivAt_solitonCaseBGConst t)).exp.const_mul S.c
    refine (((((hnum.const_add (Real.exp (S.ν * x))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦
        solitonDenom_def S solitonCaseBGConst x s)).ofReal_comp).congr_deriv
      (by simp only [id_eq, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat,
            Complex.ofReal_one]
          ring) : HasDerivAt (fun s : ℝ ↦
        (solitonDenom S solitonCaseBGConst x s : ℂ)) ((4 * (S.zeta : ℂ) * (S.ν : ℂ) - 2) *
          EmC S solitonCaseBGConst x t) t).inv hD).congr_deriv ?_
    rw [solQ_def, Complex.ofReal_div, Complex.ofReal_mul]; field_simp [hD]
  have hψ0_t : deriv (fun s ↦ solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x s 0) t =
      (2 * I * (S.P.ρ : ℂ) ^ 2 - (4 * (S.zeta : ℂ) * (S.ν : ℂ) - 2) * qC S solitonCaseBGConst x t) *
        solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x t 0 := by
    rw [show (fun s ↦ solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x s 0) = fun s : ℝ ↦
        (-I * zmC S / (S.P.ρ : ℂ)) * (Complex.exp ((2 * I * (S.P.ρ : ℂ) ^ 2) * (s : ℂ) +
          (-I * (S.P.αPlus : ℂ))) * (solitonDenom S solitonCaseBGConst x s : ℂ)⁻¹) from
      funext fun s ↦ by
        rw [solitonPsiVec_zeta_eq, Pi.smul_apply, smul_eq_mul, vecTwo_zero,
          show -I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ) =
            2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ) + -I * (S.P.αPlus : ℂ) by ring]; ring]
    rw [(((hasDerivAt_cexp_lin _ _ t).fun_mul hD_t).const_mul _).deriv,
      solitonPsiVec_zeta_eq, Pi.smul_apply, smul_eq_mul, vecTwo_zero,
      show 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) + -I * (S.P.αPlus : ℂ) =
        -I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) by ring]; ring
  have hψ1_t : deriv (fun s ↦ solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x s 1) t =
      (-(4 * (S.zeta : ℂ) * (S.ν : ℂ) - 2) * qC S solitonCaseBGConst x t) *
        solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x t 1 := by
    rw [show (fun s ↦ solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x s 1) =
        fun s : ℝ ↦ (solitonDenom S solitonCaseBGConst x s : ℂ)⁻¹ from funext fun s ↦ by
      rw [solitonPsiVec_zeta_eq, Pi.smul_apply, smul_eq_mul, vecTwo_one, mul_one],
      hD_t.deriv, solitonPsiVec_zeta_eq, Pi.smul_apply, smul_eq_mul, vecTwo_one, mul_one]
  have hnorm_u : ((‖solitonU S solitonCaseBGConst x t‖ : ℂ) ^ 2) =
      (S.P.ρ : ℂ) ^ 2 - 4 * (S.ν : ℂ) ^ 2 * (1 - qC S solitonCaseBGConst x t) *
        qC S solitonCaseBGConst x t := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
      solitonU_eq_q]
    simp only [star_zm S, star_mul, star_add, star_div₀, star_one, star_ofNat, star_I_C, star_R_C,
      star_exp_phase]; rw [exp_neg_phase_eq_inv]
    field_simp [hzm, hzp, Complex.exp_ne_zero]; ring_nf; simp only [I_sq, rho_sq_C S]; ring
  have hHψ : laxEvolutionVec 1 (solitonU S solitonCaseBGConst) (S.zeta : ℂ)
      (fun _ ↦ solitonFB S solitonCaseBBetaConst solitonCaseBBConst)
      (solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ)) (solitonCaseBφ2Plus S) x t =
      (I * (S.P.ρ : ℂ) ^ 2 + 2 * I * (S.zeta : ℂ) * discreteP S.P.ρ S.zeta) •
        solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x t := by
    rw [laxEvolutionVec_def, hsrc_sum, hψ0_t, hψ1_t, zsTimeMatrix_def, hnorm_u, hux,
      solitonU_eq_q S solitonCaseBGConst x t, solitonPsiVec_zeta_eq, S.discreteP_zeta]
    simp only [vecTwo_smul, Pi.smul_apply, smul_eq_mul, vecTwo_zero, vecTwo_one, mul_one,
      matrixTwo_mulVec_vecTwo, vecTwo_sub, vecTwo_add, vecTwo_inj, star_zm S, star_mul, star_add,
      star_div₀, star_sub, star_neg, star_pow, star_one, star_ofNat, star_I_C, star_R_C,
      star_exp_phase]; rw [exp_neg_phase_eq_inv]
    exact ⟨by field_simp [hρ, hzp, hzm, hD, Complex.exp_ne_zero]; ring_nf
              simp only [I_sq, I_pow3, I_pow4, I_pow5, rho_sq_C S]; ring,
      by field_simp [hρ, hzp, hzm, zm_ne1 S, hD, Complex.exp_ne_zero]; ring_nf
         simp only [I_sq, I_pow3, rho_sq_C S]; ring⟩
  refine ⟨hHψ, ?_⟩
  have hc_d : HasDerivAt ((solitonScatteringData S solitonCaseBGConst).c 0)
      ((-2 * I * (S.P.ρ : ℂ) ^ 2 - 4 * I * (S.zeta : ℂ) * discreteP S.P.ρ S.zeta - 2) *
        (solitonScatteringData S solitonCaseBGConst).c 0 t) t := by
    rw [show (solitonScatteringData S solitonCaseBGConst).c 0 = fun s : ℝ ↦
        (I * zmC S / (S.P.ρ : ℂ) * (S.c : ℂ)) *
          Complex.exp ((-2 * I * (S.P.ρ : ℂ) ^ 2 + 4 * (S.zeta : ℂ) * (S.ν : ℂ) - 2) * (s : ℂ) +
            I * (S.P.αMinus : ℂ)) from funext fun s ↦ by
      rw [solitonScatteringData_c, solitonCaseBGConst_eq]; congr 1; congr 1; push_cast; ring]
    refine ((hasDerivAt_cexp_lin _ _ t).const_mul _).congr_deriv ?_
    rw [S.discreteP_zeta]; ring_nf; simp only [I_sq, I_pow3, I_pow4]; ring
  have hcur := curlyHm_eq_caseB S.P 1 (solitonU S solitonCaseBGConst) 0 (fun _ ↦ S.zeta)
    (fun _ ↦ solitonFB S solitonCaseBBetaConst solitonCaseBBConst)
    (fun _ ↦ solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst)
    (solitonPhiVec S solitonCaseBGConst (S.zeta : ℂ))
    (solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ))
    (solitonCaseBφ1Minus S) (solitonCaseBφ2Plus S) (solitonScatteringData S solitonCaseBGConst).c
    (solitonCaseBAlpha S) (solitonCaseBBetaConst t) (solitonCaseBAdot S)
    (fun _ ↦ solitonCaseBBConst) (solitonCaseBH S solitonCaseBGConst x t) x t
    ⟨by linarith [S.zeta_pos, S.P.hρ], S.zeta_lt_rho⟩
    (fun a b _ ↦ Subsingleton.elim a b) hadot0
    (Filter.Eventually.of_forall fun s ↦
      solitonPhiVec_zeta_eq_c_smul_solitonPsiVec S solitonCaseBGConst x s)
    hc_d.differentiableAt (solitonPsiVec_mixed_and_diff S (S.zeta : ℂ) x t
      (fun s ↦ solitonPsiVec_satisfiesSpectralVecAt_Ioo S solitonCaseBGConst
        ⟨by linarith [S.zeta_pos, S.P.hρ], S.zeta_lt_rho⟩ x s)).1
    hF_eq (by dsimp only [solitonCaseBG]; rw [← solitonCaseBGConst_def])
    (solitonCaseB_G_props S x t).2.2.1
    (by dsimp only [solitonCaseBAlpha]; rw [solitonCaseBBConst_apply]
        simp only [Complex.ofReal_one, mul_one]; ring)
    hinv_ψ hinv_φ hadot_s
    (by rw [hinv_h, wronskian_apply]; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun k hk1 hk2 ↦ by rcases k with m | m <;> fin_cases m
                        · exact absurd rfl hk1
                        · exact absurd rfl hk2)
    (solitonCaseB_hφ12 S x t).2.1 (solitonCaseB_hφ12 S x t).2.2
  rw [hHψ, hc_d.deriv, ← smul_smul, ← solitonPhiVec_zeta_eq_c_smul_solitonPsiVec,
    show (solitonScatteringData S solitonCaseBGConst).c 0 t •
        (I * (S.P.ρ : ℂ) ^ 2 + 2 * I * (S.zeta : ℂ) * discreteP S.P.ρ S.zeta) •
          solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x t =
        (I * (S.P.ρ : ℂ) ^ 2 + 2 * I * (S.zeta : ℂ) * discreteP S.P.ρ S.zeta) •
          solitonPhiVec S solitonCaseBGConst (S.zeta : ℂ) x t by
      rw [solitonPhiVec_zeta_eq_c_smul_solitonPsiVec, smul_smul, smul_smul, mul_comm]] at hcur
  rw [solitonCaseBBetaConst_apply, solitonCaseBBConst_apply, star_I_C, Complex.ofReal_one] at hcur
  ext i; have hi := congrFun hcur i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linear_combination hi - 2 * solitonPhiVec S solitonCaseBGConst (S.zeta : ℂ) x t i * I_mul_I

/-- Joint non-vacuity of `theorem2_evolution_caseB` on any one-soliton parameter family `S` with
nontrivial Case (B) source $B_1(t) = 1$, $\beta_1(t) = i$ (phase shift $g(t) = 2t$), directly
applying `theorem2_evolution_caseB` to obtain all four scattering evolution laws. -/
theorem theorem2_evolution_caseB_soliton (S : SolitonParams) :
    let D := solitonScatteringData S (solitonGB (fun _ ↦ (I : ℂ)) (fun _ ↦ (1 : ℝ)))
    let aU : ℂ → ℝ → ℂ := fun z _ ↦ solitonCaseBAU S z
    ∀ t : ℝ, 0 ≤ t →
      ((∀ ξ : ℝ, D.a (ξ : ℂ) t = D.a (ξ : ℂ) 0) ∧
        (∀ z : ℂ, 0 < z.im → aU z t = aU z 0)) ∧
      (∀ ξ ∈ continuousSpectrum S.P.ρ, D.b (ξ : ℂ) t = D.b (ξ : ℂ) 0 *
        Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) -
          4 * I * (ξ : ℂ) * (spectralP S.P.ρ ξ : ℂ) * (t : ℂ))) ∧
      (∀ k : Fin 1, D.ξ k t = D.ξ k 0) ∧
      (∀ k : Fin 1, D.c k t = D.c k 0 *
        Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) -
          4 * I * (D.ξ k 0 : ℂ) * discreteP S.P.ρ (D.ξ k 0) * (t : ℂ) +
          I * ∫ _τ in (0 : ℝ)..t, ((I : ℂ) - star (I : ℂ)) * ((1 : ℝ) : ℂ))) := by
  have hmem : Set.Iio (-S.P.ρ) ∪ Set.Ioi S.P.ρ ⊆ continuousSpectrum S.P.ρ := fun _ hξ ↦
    mem_continuousSpectrum_iff.mpr (hξ.imp le_of_lt le_of_lt)
  have hζ_mem : S.zeta ∈ Set.Ioo (-S.P.ρ) S.P.ρ := ⟨by linarith [S.zeta_pos, S.P.hρ], S.zeta_lt_rho⟩
  have hβ_eq : solitonCaseBBetaConst = fun _ ↦ (I : ℂ) := funext solitonCaseBBetaConst_apply
  have hB_eq : solitonCaseBBConst = fun _ ↦ (1 : ℝ) := funext solitonCaseBBConst_apply
  have hB_cont : Continuous solitonCaseBBConst := by rw [hB_eq]; exact continuous_const
  have hcondB_mem := ((satisfiesConditionB_iff _ _ _ _ _ _).mp
    (solitonCaseB_satisfiesConditionB S (β₁ := solitonCaseBBetaConst) (B₁ := solitonCaseBBConst)
      hB_cont)).2
  have hg_eq : solitonCaseBGConst = solitonGB (fun _ ↦ (I : ℂ)) (fun _ ↦ (1 : ℝ)) := by
    rw [solitonCaseBGConst_def, hβ_eq, hB_eq]
  rw [← hg_eq]
  simpa only [hβ_eq, hB_eq] using
    theorem2_evolution_caseB S.P 1 (solitonU S solitonCaseBGConst)
    (solitonFMinus S solitonCaseBGConst) (solitonFPlus S solitonCaseBGConst)
    (solitonScatteringData S solitonCaseBGConst)
    (fun _ ↦ solitonFB S solitonCaseBBetaConst solitonCaseBBConst)
    (fun _ ↦ solitonCaseBG S solitonCaseBBetaConst solitonCaseBBConst)
    (fun _ ↦ solitonCaseBBConst)
    (fun _ _ ↦ solitonCaseBAlpha S) (fun _ ↦ solitonCaseBBetaConst)
    (fun _ _ ↦ solitonCaseBAdot S) (fun _ ↦ solitonCaseBH S solitonCaseBGConst)
    (solitonCaseBφCont S (solitonFMinus S solitonCaseBGConst))
    (solitonCaseBφCont S (solitonFPlus S solitonCaseBGConst))
    (fun _ ↦ solitonCaseBφ1Minus S) (fun _ ↦ solitonCaseBφ2Plus S)
    (fun z _ ↦ solitonCaseBAU S z)
    (fun x t _ ↦ (solitonCaseB_G_props S x t).2.2.2)
    (solitonU_isScatteringDataFor S solitonCaseBGConst)
    ((satisfiesConditionB_iff _ _ _ _ _ _).mpr ⟨fun _ ↦ hB_cont,
      fun n t ht ↦ by
      fin_cases n; simp_rw [solitonScatteringData_ξ]
      exact ⟨(hcondB_mem 0 t ht).1,
        fun x ↦ by
          simpa only [← solitonCaseBGConst_def] using
            solitonFB_satisfiesSpectralVecAt S solitonCaseBBetaConst solitonCaseBBConst x t,
        fun x ↦ (solitonCaseB_G_props S x t).1,
        fun x ↦ by rw [solitonCaseBBConst_apply]; exact (solitonCaseB_G_props S x t).2.1⟩⟩)
    (fun _ ↦ by rw [hβ_eq]; exact continuous_const)
    (fun x t _ ↦ solitonU_reg S x t (hasDerivAt_solitonCaseBGConst t).differentiableAt)
    (fun ξ hξ t _ ↦ ⟨by simp_rw [solitonScatteringData_a]; exact differentiableAt_const _,
      by simp_rw [solitonScatteringData_b]; exact differentiableAt_const _, fun i j ↦ by
      have hφ := (solitonPhiVec_mixed_and_diff S (ξ : ℂ) 0 t
        (fun s ↦ solitonPhiVec_satisfiesSpectralVecAt_cont S solitonCaseBGConst (hmem hξ) 0 s)).1
      have hψ := (solitonPsiVec_mixed_and_diff S (ξ : ℂ) 0 t
        (fun s ↦ solitonPsiVec_satisfiesSpectralVecAt_cont S solitonCaseBGConst (hmem hξ) 0 s)).1
      simp_rw [solitonFPlus_def, fromCols_def]
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, matrixTwo_zero_zero,
        matrixTwo_zero_one, matrixTwo_one_zero, matrixTwo_one_one, Pi.smul_apply, smul_eq_mul]
      exacts [(hφ 0).const_mul _, hψ 0, (hφ 1).const_mul _, hψ 1]⟩)
    (fun ξ hξ x t _ ↦ by
      have hφ := (solitonPhiVec_mixed_and_diff S (ξ : ℂ) x t
        (fun s ↦ solitonPhiVec_satisfiesSpectralVecAt_cont S solitonCaseBGConst (hmem hξ) x s)).2
      have hψ := (solitonPsiVec_mixed_and_diff S (ξ : ℂ) x t
        (fun s ↦ solitonPsiVec_satisfiesSpectralVecAt_cont S solitonCaseBGConst (hmem hξ) x s)).2
      simp_rw [col0_solitonFMinus, col1_solitonFMinus, col0_solitonFPlus, col1_solitonFPlus]
      exact ⟨hφ, hasZSMixedDerivAt_const_smul _ _ _ _ _ _ hψ,
        hasZSMixedDerivAt_const_smul _ _ _ _ _ _ hφ, hψ⟩)
    (fun ξ hξ t _ i j ↦ by
      have hξc := hmem hξ
      obtain ⟨huM, huP, huxM, huxP⟩ := solitonU_tendsto_asymp S solitonCaseBGConst t
      have h1 := soliton_cont_model_and_deriv_lim S hξc t
      exact ⟨(h1 i j).1, (h1 i j).2.1,
        by simpa only [BoundaryParams.jostModelMinus_def] using
          soliton_laxDiff_lim S hξc S.P.αMinus (solitonFMinus S solitonCaseBGConst (ξ : ℂ)) atBot t
            (by simpa only [BoundaryParams.bgMinus_def] using huM) huxM
            (fun a b ↦ by simpa only [BoundaryParams.jostModelMinus_def] using (h1 a b).1)
            (fun a b ↦ by simpa only [BoundaryParams.jostModelMinus_def] using (h1 a b).2.2.1) i j,
        by simpa only [BoundaryParams.jostModelPlus_def] using
          soliton_laxDiff_lim S hξc S.P.αPlus (solitonFPlus S solitonCaseBGConst (ξ : ℂ)) atTop t
            (by simpa only [BoundaryParams.bgPlus_def] using huP) huxP
            (fun a b ↦ by simpa only [BoundaryParams.jostModelPlus_def] using (h1 a b).2.1)
            (fun a b ↦ by simpa only [BoundaryParams.jostModelPlus_def] using (h1 a b).2.2.2) i j⟩)
    (fun ξ hξ t _ n i j ↦ by
      fin_cases n; simp_rw [solitonScatteringData_ξ]; exact solitonCaseB_hsrc_asymp S hξ t i j)
    (fun ξ hξ x t _ k ↦ by
      have hd : I * ((ξ : ℂ) - (S.zeta : ℂ)) ≠ 0 := mul_ne_zero I_ne_zero <| by
        rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]; rcases hξ with hL | hR
        · linarith [Set.mem_Iio.mp hL, S.zeta_pos, S.P.hρ]
        · linarith [Set.mem_Ioi.mp hR, S.zeta_lt_rho]
      have hev : extEigenvalue (solitonScatteringData S solitonCaseBGConst).ξ k t = S.zeta := by
        rcases k with m | m
        · rw [extEigenvalue_inl, solitonScatteringData_ξ]
        · rw [extEigenvalue_inr, solitonScatteringData_ξ]
      rw [hev]; dsimp only [solitonCaseBφCont]
      simp only [vecTwo_zero, vecTwo_one, mul_div_cancel₀ _ hd, add_neg_cancel, and_self])
    (fun _ _ ↦ by
      simp_rw [solitonScatteringData_a, solitonScatteringData_b]
      exact ⟨solitonA_continuousOn_cont S, continuousOn_const⟩)
    (fun _ _ z hz ↦ (solitonCaseBAU_analyticOnNhd S z (by
      rw [solitonCaseBHalfPlane_def]
      exact lt_trans (by linarith [S.hν])
        (show 0 < z.im from hz))).differentiableAt.differentiableWithinAt)
    (fun _ _ ↦ (solitonCaseBAU_analyticOnNhd S).continuousOn.mono fun z hz ↦ by
      rw [solitonCaseBHalfPlane_def]; change -S.ν / 2 < z.im
      rcases hz with h | ⟨h, _⟩ <;> linarith [S.hν])
    (fun ξ _ _ hξ ↦ by
      rw [solitonScatteringData_a, solitonA_def, solitonSpectralZ_cont S.P.hρ hξ,
        Complex.ofReal_add, solitonCaseBAU_def])
    (fun ξ _ _ hξ ↦ by rw [solitonScatteringData_a]; exact (solitonCaseBAU_eq_a_gap S hξ).2.symm)
    (fun k ↦ by
      rw [show (solitonScatteringData S solitonCaseBGConst).ξ k = fun _ ↦ S.zeta from
        funext fun s ↦ solitonScatteringData_ξ S solitonCaseBGConst k s]; exact continuousOn_const)
    (fun a b _ ↦ Subsingleton.elim a b)
    (fun m t _ ↦ by
      fin_cases m; simp only [Fin.zero_eta]
      obtain ⟨hadot0, hadot_s, _, _, _⟩ := solitonCaseB_involution_props S solitonCaseBGConst 0 t
      refine ⟨by rw [solitonScatteringData_c]; exact mul_ne_zero (mul_ne_zero (div_ne_zero
          (mul_ne_zero I_ne_zero S.zeta_sub_I_nu_ne_zero) S.rho_ne_zero)
          (Complex.ofReal_ne_zero.mpr (ne_of_gt S.hc))) (Complex.exp_ne_zero _),
        ?_, hadot0, hadot_s⟩
      rw [show (solitonScatteringData S solitonCaseBGConst).c 0 = fun s : ℝ ↦
          (I * zmC S / (S.P.ρ : ℂ) * (S.c : ℂ)) *
            Complex.exp ((-2 * I * (S.P.ρ : ℂ) ^ 2 + 4 * (S.zeta : ℂ) * (S.ν : ℂ) - 2) *
              (s : ℂ) + I * (S.P.αMinus : ℂ)) from funext fun s ↦ by
        rw [solitonScatteringData_c, solitonCaseBGConst_eq]; congr 1; congr 1; push_cast; ring]
      exact ((hasDerivAt_cexp_lin _ _ t).const_mul _).differentiableAt)
    (fun m x t _ ↦ by
      fin_cases m; simp_rw [solitonScatteringData_ξ, col0_solitonFMinus, col1_solitonFPlus]
      exact ⟨(solitonPsiVec_mixed_and_diff S (S.zeta : ℂ) x t
          (fun s ↦ solitonPsiVec_satisfiesSpectralVecAt_Ioo S solitonCaseBGConst hζ_mem x s)).1,
        solitonPhiVec_satisfiesSpectralVecAt_Ioo S solitonCaseBGConst hζ_mem x t,
        solitonPsiVec_satisfiesSpectralVecAt_Ioo S solitonCaseBGConst hζ_mem x t⟩)
    (fun m x t _ ↦ by
      fin_cases m; simp_rw [solitonScatteringData_ξ, col0_solitonFMinus, col1_solitonFPlus]
      exact ⟨(solitonPhiVec_mixed_and_diff S (S.zeta : ℂ) x t
          (fun s ↦ solitonPhiVec_satisfiesSpectralVecAt_Ioo S solitonCaseBGConst hζ_mem x s)).2,
        (solitonPsiVec_mixed_and_diff S (S.zeta : ℂ) x t
          (fun s ↦ solitonPsiVec_satisfiesSpectralVecAt_Ioo S solitonCaseBGConst hζ_mem x s)).2⟩)
    (fun m x t _ ↦ by
      fin_cases m; simp_rw [solitonScatteringData_ξ, col0_solitonFMinus, col1_solitonFPlus]
      obtain ⟨_, _, hinv_ψ, hinv_φ, hinv_h⟩ :=
        solitonCaseB_involution_props S solitonCaseBGConst x t
      exact ⟨solitonFB_eq_alpha_psi S x t,
        by dsimp only [solitonCaseBG]; rw [← solitonCaseBGConst_def],
        (solitonCaseB_G_props S x t).2.2.1, hinv_ψ, hinv_φ, hinv_h⟩)
    (fun m x t _ ↦ by
      fin_cases m; simp_rw [solitonScatteringData_ξ, col0_solitonFMinus, col1_solitonFPlus]
      obtain ⟨hd, h1, h2⟩ := solitonCaseB_hφ12 S x t
      exact ⟨fun k hk1 hk2 ↦ by
          rcases k with n | n <;> fin_cases n
          · exact absurd rfl hk1
          · exact absurd rfl hk2,
        fun k _ ↦ hd k, h1, h2⟩)
    (fun m t _ i ↦ by
      fin_cases m; simp_rw [solitonScatteringData_ξ, col0_solitonFMinus, col1_solitonFPlus]
      exact solitonCaseB_hdisc_lim S t i)
    (fun m t _ i ↦ by
      fin_cases m; simp_rw [solitonScatteringData_ξ, col0_solitonFMinus, col1_solitonFPlus]
      obtain ⟨hL1, hL2⟩ := solitonCaseB_hdisc_lim S t i
      have h1 : Tendsto (fun x : ℝ ↦
          (-I * (S.P.ρ : ℂ) ^ 2 - 2 * I * (S.zeta : ℂ) * discreteP S.P.ρ S.zeta) *
          (Complex.exp (I * discreteP S.P.ρ S.zeta * (x : ℂ)) *
            (solitonPhiVec S solitonCaseBGConst (S.zeta : ℂ) x t i -
              col0 (S.P.jostModelMinus (S.zeta : ℂ) (discreteP S.P.ρ S.zeta) x t) i)))
          atBot (𝓝 0) := by simpa only [mul_zero] using tendsto_const_nhds.mul hL1
      have h2 : Tendsto (fun x : ℝ ↦
          (I * (S.P.ρ : ℂ) ^ 2 + 2 * I * (S.zeta : ℂ) * discreteP S.P.ρ S.zeta) *
          (Complex.exp (-I * discreteP S.P.ρ S.zeta * (x : ℂ)) *
            (solitonPsiVec S solitonCaseBGConst (S.zeta : ℂ) x t i -
              col1 (S.P.jostModelPlus (S.zeta : ℂ) (discreteP S.P.ρ S.zeta) x t) i)))
          atTop (𝓝 0) := by simpa only [mul_zero] using tendsto_const_nhds.mul hL2
      exact ⟨h1.congr fun x ↦ by
          rw [(solitonCaseB_lax_exact S x t).2, Pi.smul_apply, smul_eq_mul]; ring,
        h2.congr fun x ↦ by
          rw [(solitonCaseB_lax_exact S x t).1, Pi.smul_apply, smul_eq_mul]; ring⟩)

/-- Concrete joint non-vacuity of `theorem2_evolution_caseB` on `exampleSolitonParams`
($N = 1$, $\rho = 1$, $\nu = 4/5$, $\zeta = 3/5$, $c = 1$) with $B_1(t) = 1$, $\beta_1(t) = i$,
and $g(t) = 2t$, combining all four scattering evolution laws from `theorem2_evolution_caseB` with
`InPotentialClass` and `SatisfiesInitialDecay`. -/
theorem theorem2_evolution_caseB_example1 :
    let S := exampleSolitonParams
    let g := solitonGB (fun _ ↦ (I : ℂ)) (fun _ ↦ (1 : ℝ))
    let u := solitonU S g
    let D := solitonScatteringData S g
    let aU : ℂ → ℝ → ℂ := fun z _ ↦ solitonCaseBAU S z
    (∀ t : ℝ, g t = 2 * t) ∧
      InPotentialClass S.P u ∧
      SatisfiesInitialDecay S.P (fun x ↦ u x 0) ∧
      ∀ t : ℝ, 0 ≤ t →
        ((∀ ξ : ℝ, D.a (ξ : ℂ) t = D.a (ξ : ℂ) 0) ∧
          (∀ z : ℂ, 0 < z.im → aU z t = aU z 0)) ∧
        (∀ ξ ∈ continuousSpectrum S.P.ρ, D.b (ξ : ℂ) t = D.b (ξ : ℂ) 0 *
          Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) -
            4 * I * (ξ : ℂ) * (spectralP S.P.ρ ξ : ℂ) * (t : ℂ))) ∧
        (∀ k : Fin 1, D.ξ k t = D.ξ k 0) ∧
        (∀ k : Fin 1, D.c k t = D.c k 0 *
          Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) -
            4 * I * (D.ξ k 0 : ℂ) * discreteP S.P.ρ (D.ξ k 0) * (t : ℂ) +
            I * ∫ _τ in (0 : ℝ)..t, ((I : ℂ) - star (I : ℂ)) * ((1 : ℝ) : ℂ))) := by
  have hg_eq : solitonCaseBGConst = solitonGB (fun _ ↦ (I : ℂ)) (fun _ ↦ (1 : ℝ)) := by
    rw [solitonCaseBGConst_def,
      show solitonCaseBBetaConst = fun _ ↦ (I : ℂ) from funext solitonCaseBBetaConst_apply,
      show solitonCaseBBConst = fun _ ↦ (1 : ℝ) from funext solitonCaseBBConst_apply]
  refine ⟨by rw [← hg_eq]; exact solitonCaseBGConst_eq,
    by rw [← hg_eq]; exact solitonU_inPotentialClass exampleSolitonParams solitonCaseBGConst,
    ?_, theorem2_evolution_caseB_soliton exampleSolitonParams⟩
  rw [← hg_eq]
  exact solitonU0_satisfiesInitialDecay exampleSolitonParams solitonCaseBGConst

end
end

end Papers.arxiv_2301_04588
