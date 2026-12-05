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

public import Papers.arxiv_2310_14640.WaveAmplitude
public import Papers.arxiv_2310_14640.OscillatoryAsymptotics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Asymptotic Closures and the Anisotropic Inertial Wave Kinetic Equation

This module formalizes Sections 3.1 and 3.2 (`arxiv-v1.tex` lines 360–549, equations (43)–(64)) of
Sébastien Galtier, "A multiple time scale approach for anisotropic inertial wave turbulence"
(`arXiv:2310.14640v1`):

- Second-order moment expansion up to `O(ε²)`, diagonal secular polarity selection `s = s'` under
  `ω_{-k} = -ω_k`, and first closure `∂_{T₁} ⟨a_{k,0}^s a_{k',0}^{s'}⟩ = 0` (Eqs. 43–48),
  extended to `n`-th order moments (Eqs. 56–58).
- Order `O(ε²)` expansion, fourth-order cumulant decomposition, vanishing of the `k = 0` pairing
  and transverse fourth-order cumulant `O(t)` growth, and evaluation of the two Gaussian
  contractions of `⟨b_{k,1}^s b_{-k,1}^s⟩` (Eqs. 49–55).
- Evaluation of `⟨a_{k,0}^s b_{-k,2}^s + a_{-k,0}^s b_{k,2}^s⟩`, vanishing of nested four-wave
  frequency mismatches, cancellation of Cauchy principal-value `i p.v.(1 / Ω)` parts between `k`
  and `-k`, and the `T₂` cumulant evolution equation (Eqs. 59–63).
- Perpendicular triangle area and Law of Sines geometry, derivation of the anisotropic kinetic
  equation (corrected Eq. 64), explicit non-degenerate counterexample to the printed signs in
  Eq. (64), Rayleigh–Jeans equipartition, and detailed triadic energy conservation.

## Main declarations

- `Papers.arxiv_2310_14640.secondMomentExpand_eq`,
  `Papers.arxiv_2310_14640.anisoInertialFreq_neg`,
  `Papers.arxiv_2310_14640.freqMismatch_neg_triad`,
  `Papers.arxiv_2310_14640.freqMismatch_neg_triad_neg_pol`,
  `Papers.arxiv_2310_14640.freqMismatch_neg_triad_eq_neg_iff`,
  `Papers.arxiv_2310_14640.secondOrderEps1_eq`,
  `Papers.arxiv_2310_14640.tendsto_inv_mul_integral_phaseDelta_eq_zero`,
  `Papers.arxiv_2310_14640.firstClosure_T1_eq_zero`: `T₁` closure at order `2` (Eqs. 43–48).
- `Papers.arxiv_2310_14640.nthOrderMomentEps1`, `Papers.arxiv_2310_14640.nthOrderEps1_eq`,
  `Papers.arxiv_2310_14640.nthOrderClosure_T1_eq_zero`: all-order `T₁` closure (Eqs. 56–58).
- `Papers.arxiv_2310_14640.secondOrderEps2_eq`,
  `Papers.arxiv_2310_14640.fourthOrderGaussianExpand`,
  `Papers.arxiv_2310_14640.b1_contraction_pair1_eq_zero`,
  `Papers.arxiv_2310_14640.b1_contraction_pair23_eq`,
  `Papers.arxiv_2310_14640.tendsto_inv_mul_prod_phaseDelta_eq_zero`: `O(ε²)` expansion and
  `⟨b₁ b'₁⟩` contractions (Eqs. 49–55).
- `Papers.arxiv_2310_14640.b2_contraction_pair1_eq_zero`,
  `Papers.arxiv_2310_14640.b2_contraction_pair23_eq`,
  `Papers.arxiv_2310_14640.secularKernel_neg_eq_star`,
  `Papers.arxiv_2310_14640.secularKernel_add_neg`, `Papers.arxiv_2310_14640.b2_k_add_neg_k_eq`,
  `Papers.arxiv_2310_14640.secular_closure_T2_eq`: `⟨a₀ b'₂ + a'₀ b₂⟩` contractions, principal
  value cancellation, and `T₂` closure (Eqs. 59–63).
- `Papers.arxiv_2310_14640.cross_perp_sq_eq_triAreaSq`,
  `Papers.arxiv_2310_14640.triAreaSq_symm_add`,
  `Papers.arxiv_2310_14640.exists_oppositeAngle_perp`,
  `Papers.arxiv_2310_14640.kineticTriadIntegrand`,
  `Papers.arxiv_2310_14640.kineticEquation_eq_kineticTriadIntegrand`,
  `Papers.arxiv_2310_14640.kineticEquation_integrand_eq`,
  `Papers.arxiv_2310_14640.counterexample_eq64_sign`,
  `Papers.arxiv_2310_14640.kineticTriadIntegrand_equipartition`,
  `Papers.arxiv_2310_14640.kineticTriadIntegrand_energy_conservation`: triangle geometry,
  anisotropic kinetic equation, sign erratum, equipartition, and energy conservation (Eq. 64).

## Source correspondence

- `arxiv-v1.tex` lines 360–405: Section 3.1, equations (43)–(48) (first closure at time `T₁`).
- `arxiv-v1.tex` lines 407–549: Section 3.2, equations (49)–(64) (second closure at time `T₂` and
  anisotropic kinetic equation).

## Formalization Notes

- Equation (64) (`arxiv-v1.tex:543-546`) prints
  `[s ω_k e_p e_q + s_p ω_p e_k e_q + s_q ω_q e_k e_p]` on `k = p + q` with
  `s ω_k - s_p ω_p - s_q ω_q = 0`. Since `L_{p,-q,k}^{s_p s_q s} = -(s_p ω_p / (s ω_k)) L_{kpq}` on
  `k = p + q`, symmetrizing equation (63) yields minus signs
  `[s ω_k e_p e_q - s_p ω_p e_k e_q - s_q ω_q e_k e_p]` (`kineticEquation_integrand_eq`,
  counterexample `counterexample_eq64_sign`), required for equipartition and energy conservation.
-/

@[expose] public section

namespace Papers.arxiv_2310_14640

open Filter MeasureTheory Set
open scoped Matrix Topology

private lemma anisoInertialFreq_def (Ω₀ : ℝ) (ePar k : Fin 3 → ℝ) :
    anisoInertialFreq Ω₀ ePar k = 2 * Ω₀ * kPar ePar k / kPerp ePar k := rfl

private lemma freqMismatch_def (ωk ωp ωq : ℝ) (s sp sq : Polarity) :
    freqMismatch ωk ωp ωq s sp sq = s.toReal * ωk - sp.toReal * ωp - sq.toReal * ωq := rfl

private lemma couplingCoeff_def (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ) (s sp sq : Polarity) :
    couplingCoeff Ω₀ ePar k p q s sp sq =
      inertialFreq Ω₀ ePar k * ((ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) /
        (8 * kPerp ePar k * kPerp ePar p * kPerp ePar q)) * (sp.toReal * sq.toReal) *
        ((sq.toReal * kPerp ePar q - sp.toReal * kPerp ePar p) /
          (s.toReal * inertialFreq Ω₀ ePar k)) *
        (s.toReal * kPerp ePar k + sp.toReal * kPerp ePar p + sq.toReal * kPerp ePar q) := rfl

/-! ### 1. Second-Order Moment Expansion and First Asymptotic Closure at T₁ (Eqs. 43–48) -/

/-- Perturbative expansion of `(a₀ + ε a₁ + ε² a₂)(a'₀ + ε a'₁ + ε² a'₂)` grouped by powers of `ε`
(`arxiv-v1.tex:364-369`, equation (43)). -/
theorem secondMomentExpand_eq (ε : ℝ) (a₀ a₁ a₂ a₀' a₁' a₂' : ℂ) :
    multiScaleExpand ε a₀ a₁ a₂ * multiScaleExpand ε a₀' a₁' a₂' =
      a₀ * a₀' + (ε : ℂ) * (a₀ * a₁' + a₁ * a₀') +
        (ε : ℂ) ^ 2 * (a₀ * a₂' + a₁ * a₁' + a₂ * a₀') +
        (ε : ℂ) ^ 3 * (a₁ * a₂' + a₂ * a₁') + (ε : ℂ) ^ 4 * (a₂ * a₂') := by
  rw [multiScaleExpand_def, multiScaleExpand_def]; ring

/-- Odd parity of the anisotropic inertial wave frequency: `ω_{-k} = -ω_k`. -/
@[simp]
theorem anisoInertialFreq_neg (Ω₀ : ℝ) (ePar k : Fin 3 → ℝ) :
    anisoInertialFreq Ω₀ ePar (-k) = -anisoInertialFreq Ω₀ ePar k := by
  rw [anisoInertialFreq_def, anisoInertialFreq_def, kPar_neg, kPerp_neg]; ring

/-- Opposite-wavevector frequency mismatch in the diagonal polarity sector (`arxiv-v1.tex:376-378`,
equation (44)): `Ω_{-k,-p,-q}^{s s_p s_q} = -Ω_{k,pq}^{s s_p s_q}`. -/
theorem freqMismatch_neg_triad (ωk ωp ωq : ℝ) (s sp sq : Polarity) :
    freqMismatch (-ωk) (-ωp) (-ωq) s sp sq = -freqMismatch ωk ωp ωq s sp sq := by
  rw [freqMismatch_def, freqMismatch_def]; ring

/-- Opposite-polarity mismatch `s' = -s` on `(-ωk, -ωp, -ωq)` gives `s ω_k + s_p ω_p + s_q ω_q`,
explaining why `s = s'` is the secular sector (`arxiv-v1.tex:376-378`). -/
theorem freqMismatch_neg_triad_neg_pol (ωk ωp ωq : ℝ) (s sp sq : Polarity) :
    freqMismatch (-ωk) (-ωp) (-ωq) (-s) sp sq =
      s.toReal * ωk + sp.toReal * ωp + sq.toReal * ωq := by
  rw [freqMismatch_def, Polarity.toReal_neg_pol]; ring

/-- For `ω_k ≠ 0`, `Ω_{-k,-p,-q}^{s' s_p s_q} = -Ω_{k,pq}^{s s_p s_q}` holds iff `s' = s`
(`arxiv-v1.tex:376-378`). -/
theorem freqMismatch_neg_triad_eq_neg_iff {ωk : ℝ} (hωk : ωk ≠ 0) (ωp ωq : ℝ)
    (s s' sp sq : Polarity) :
    freqMismatch (-ωk) (-ωp) (-ωq) s' sp sq = -freqMismatch ωk ωp ωq s sp sq ↔ s' = s := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [freqMismatch_def, freqMismatch_def] at h
    have hd := (mul_eq_zero.mp (show (s'.toReal - s.toReal) * ωk = 0 by linarith)).resolve_right hωk
    cases s <;> cases s' <;> norm_num at hd <;> rfl
  · rintro rfl; exact freqMismatch_neg_triad ωk ωp ωq s' sp sq

/-- Order `O(ε¹)` second-moment identity (`arxiv-v1.tex:386-390`, equation (45)). -/
theorem secondOrderEps1_eq (t : ℝ) (a₀ dT1_a₀ b₁ a₀' dT1_a₀' b₁' : ℂ) :
    a₀ * (-(t : ℂ) * dT1_a₀' + b₁') + (-(t : ℂ) * dT1_a₀ + b₁) * a₀' =
      -(t : ℂ) * (a₀ * dT1_a₀' + dT1_a₀ * a₀') + (a₀ * b₁' + b₁ * a₀') := by ring

private lemma tendsto_inv_ofReal_complex :
    Tendsto (fun t : ℝ ↦ ((1 / t : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ (1 : ℝ) / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h

/-- Sublinear growth of `∫ φ(X) Δ(X, t) dX` (`arxiv-v1.tex:392-399`, equations (46)–(47)). -/
theorem tendsto_inv_mul_integral_phaseDelta_eq_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun t : ℝ ↦ ((1 / t : ℝ) : ℂ) * ∫ X : ℝ, (φ X : ℂ) * phaseDelta X t) atTop (𝓝 0) := by
  simpa using tendsto_inv_ofReal_complex.mul (tendsto_integral_phaseDelta hφ hφ_supp)

/-- First asymptotic closure at time `T₁` (`arxiv-v1.tex:400-403`, equation (48)): if
`(1 / t) R(t) → 0` as `t → +∞` and `-t dT1_m + R(t)` is eventually bounded, then `dT1_m = 0`. -/
theorem firstClosure_T1_eq_zero {dT1_m : ℂ} {R : ℝ → ℂ}
    (hR : Tendsto (fun t : ℝ ↦ ((1 / t : ℝ) : ℂ) * R t) atTop (𝓝 0))
    (hbdd : ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ‖-(t : ℂ) * dT1_m + R t‖ ≤ C) : dT1_m = 0 := by
  obtain ⟨C, hC⟩ := hbdd
  have hM : Tendsto (fun t : ℝ ↦ ((1 / t : ℝ) : ℂ) * (-(t : ℂ) * dT1_m + R t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun t : ℝ ↦ max C 0 / t) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hC] with t ht hCt
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ht)]
    calc (1 / t) * ‖-(t : ℂ) * dT1_m + R t‖
        ≤ (1 / t) * max C 0 :=
          mul_le_mul_of_nonneg_left (hCt.trans (le_max_left C 0)) (by positivity)
      _ = max C 0 / t := by ring
  have hsub : Tendsto (fun t : ℝ ↦ ((1 / t : ℝ) : ℂ) * R t -
      ((1 / t : ℝ) : ℂ) * (-(t : ℂ) * dT1_m + R t)) atTop (𝓝 0) := by simpa using hR.sub hM
  refine tendsto_nhds_unique tendsto_const_nhds (hsub.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast; field_simp [htc]; ring

/-! ### 2. n-th Order Moment Hierarchy and All-Order T₁ Closure (Eqs. 56–58) -/

/-- Order `O(ε¹)` `n`-point moment sum `∑_j a_{j,1} ∏_{i ≠ j} a_{i,0}` (`arxiv-v1.tex:466-470`,
equation (56)). -/
def nthOrderMomentEps1 {n : ℕ} (a₀ a₁ : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, a₁ j * ∏ i ∈ Finset.univ.erase j, a₀ i

theorem nthOrderMomentEps1_def {n : ℕ} (a₀ a₁ : Fin n → ℂ) :
    nthOrderMomentEps1 a₀ a₁ = ∑ j : Fin n, a₁ j * ∏ i ∈ Finset.univ.erase j, a₀ i := rfl

/-- Order `O(ε¹)` `n`-th moment decomposition (`arxiv-v1.tex:473-480`, equation (57)). -/
theorem nthOrderEps1_eq {n : ℕ} (t : ℝ) (a₀ dT1_a₀ b₁ : Fin n → ℂ) :
    nthOrderMomentEps1 a₀ (fun j ↦ -(t : ℂ) * dT1_a₀ j + b₁ j) =
      -(t : ℂ) * (∑ j : Fin n, dT1_a₀ j * ∏ i ∈ Finset.univ.erase j, a₀ i) +
        nthOrderMomentEps1 a₀ b₁ := by
  simp only [nthOrderMomentEps1, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- All-order `T₁` asymptotic closure (`arxiv-v1.tex:481-485`, equation (58)) deduced via
`firstClosure_T1_eq_zero`. -/
theorem nthOrderClosure_T1_eq_zero {n : ℕ} {α : Type*} (E : (α → ℂ) →ₗ[ℂ] ℂ)
    (a₀ dT1_a₀ : Fin n → α → ℂ) (b₁ : ℝ → Fin n → α → ℂ)
    (hR : Tendsto (fun t : ℝ ↦ ((1 / t : ℝ) : ℂ) *
      E (fun ω ↦ nthOrderMomentEps1 (fun i ↦ a₀ i ω) (fun j ↦ b₁ t j ω))) atTop (𝓝 0))
    (hbdd : ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ‖E (fun ω ↦ nthOrderMomentEps1 (fun i ↦ a₀ i ω)
      (fun j ↦ -(t : ℂ) * dT1_a₀ j ω + b₁ t j ω))‖ ≤ C) :
    E (fun ω ↦ ∑ j : Fin n, dT1_a₀ j ω * ∏ i ∈ Finset.univ.erase j, a₀ i ω) = 0 := by
  obtain ⟨C, hC⟩ := hbdd
  refine firstClosure_T1_eq_zero hR ⟨C, hC.mono fun t ht ↦ ?_⟩
  have hfun : (fun ω ↦ nthOrderMomentEps1 (fun i ↦ a₀ i ω)
      (fun j ↦ -(t : ℂ) * dT1_a₀ j ω + b₁ t j ω)) =
      (-(t : ℂ)) • (fun ω ↦ ∑ j : Fin n, dT1_a₀ j ω * ∏ i ∈ Finset.univ.erase j, a₀ i ω) +
        (fun ω ↦ nthOrderMomentEps1 (fun i ↦ a₀ i ω) (fun j ↦ b₁ t j ω)) := by
    ext ω; exact nthOrderEps1_eq t (fun i ↦ a₀ i ω) (fun j ↦ dT1_a₀ j ω) (fun j ↦ b₁ t j ω)
  rw [hfun, map_add, map_smul, smul_eq_mul] at ht; exact ht

/-! ### 3. Second-Order O(ε²) Expansion and ⟨b₁ b'₁⟩ Contractions (Eqs. 49–55) -/

/-- Exact `O(ε²)` second-moment algebraic expansion (`arxiv-v1.tex:411-424`, equations (49)–(50)).
-/
theorem secondOrderEps2_eq (t : ℝ)
    (a₀ dT1_a₀ d2T1_a₀ dT2_a₀ b₁ b₂ a₀' dT1_a₀' d2T1_a₀' dT2_a₀' b₁' b₂' : ℂ) :
    (-(t : ℂ) * dT1_a₀ + b₁) * (-(t : ℂ) * dT1_a₀' + b₁') +
        a₀ * (((t : ℂ) ^ 2 / 2) * d2T1_a₀' - (t : ℂ) * dT2_a₀' + b₂') +
        (((t : ℂ) ^ 2 / 2) * d2T1_a₀ - (t : ℂ) * dT2_a₀ + b₂) * a₀' =
      ((t : ℂ) ^ 2 / 2) * (d2T1_a₀ * a₀' + 2 * dT1_a₀ * dT1_a₀' + a₀ * d2T1_a₀') -
        (t : ℂ) * (dT2_a₀ * a₀' + a₀ * dT2_a₀') + b₁ * b₁' -
        (t : ℂ) * (dT1_a₀ * b₁' + b₁ * dT1_a₀') + (a₀ * b₂' + a₀' * b₂) := by ring

/-- Zero-mean fourth-order moment decomposition into fourth-order cumulant `c₄` plus the three
second-order pairings (`arxiv-v1.tex:440-445, 509-514`, equations (53) and (61)). -/
def fourthOrderGaussianExpand (c₄ c2_12 c2_34 c2_13 c2_24 c2_14 c2_23 : ℂ) : ℂ :=
  c₄ + c2_12 * c2_34 + c2_13 * c2_24 + c2_14 * c2_23

theorem fourthOrderGaussianExpand_def (c₄ c2_12 c2_34 c2_13 c2_24 c2_14 c2_23 : ℂ) :
    fourthOrderGaussianExpand c₄ c2_12 c2_34 c2_13 c2_24 c2_14 c2_23 =
      c₄ + c2_12 * c2_34 + c2_13 * c2_24 + c2_14 * c2_23 := rfl

/-- Vanishing of the `δ(p + q) δ(p' + q')` pairing in equation (54) (`arxiv-v1.tex:451, 456`). -/
theorem b1_contraction_pair1_eq_zero (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ)
    (s sp sq : Polarity) (hk : k = p + q) (hpq : p + q = 0) :
    couplingCoeff Ω₀ ePar k p q s sp sq = 0 := by rw [hk, hpq, couplingCoeff_zero_left]

/-- Combination of the two Gaussian contractions `(p', q', s_{p'}, s_{q'}) = (-p, -q, s_p, s_q)`
and `(-q, -p, s_q, s_p)` on `k' = -k`, `s' = s` (`arxiv-v1.tex:452-463`, equations (54)–(55)). -/
theorem b1_contraction_pair23_eq (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ)
    (ωk ωp ωq : ℝ) (s sp sq : Polarity) (q_p q_q : ℂ) (t : ℝ) :
    let Ω := freqMismatch ωk ωp ωq s sp sq
    (couplingCoeff Ω₀ ePar k p q s sp sq : ℂ) *
        (couplingCoeff Ω₀ ePar (-k) (-p) (-q) s sp sq : ℂ) * (q_p * q_q) *
        (phaseDelta Ω t * phaseDelta (freqMismatch (-ωk) (-ωp) (-ωq) s sp sq) t) +
      (couplingCoeff Ω₀ ePar k p q s sp sq : ℂ) *
        (couplingCoeff Ω₀ ePar (-k) (-q) (-p) s sq sp : ℂ) * (q_p * q_q) *
        (phaseDelta Ω t * phaseDelta (freqMismatch (-ωk) (-ωq) (-ωp) s sq sp) t) =
      2 * (couplingCoeff Ω₀ ePar k p q s sp sq : ℂ) ^ 2 * (q_p * q_q) *
        (phaseDelta Ω t * phaseDelta (-Ω) t) := by
  intro Ω
  have hL2 : couplingCoeff Ω₀ ePar (-k) (-q) (-p) s sq sp =
      couplingCoeff Ω₀ ePar k p q s sp sq := by rw [couplingCoeff_neg_all, couplingCoeff_swap_pq]
  have hΩ2 : freqMismatch (-ωk) (-ωq) (-ωp) s sq sp = -Ω := by
    dsimp only [Ω]; rw [freqMismatch_def, freqMismatch_def]; ring
  rw [couplingCoeff_neg_all, hL2, freqMismatch_neg_triad, hΩ2]; ring

/-- Sublinear growth (zero `O(t)` secular contribution) of a transverse fourth-order cumulant
product of oscillatory integrals (`arxiv-v1.tex:450, 456-457`, equation (54)). -/
theorem tendsto_inv_mul_prod_phaseDelta_eq_zero {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hψ : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun t : ℝ ↦ ((1 / t : ℝ) : ℂ) *
        ((∫ X : ℝ, (φ X : ℂ) * phaseDelta X t) * (∫ Y : ℝ, (ψ Y : ℂ) * phaseDelta Y t)))
      atTop (𝓝 0) := by
  simpa using tendsto_inv_ofReal_complex.mul
    ((tendsto_integral_phaseDelta hφ hφ_supp).mul (tendsto_integral_phaseDelta hψ hψ_supp))

/-! ### 4. Fifth Term ⟨a₀ b'₂ + a'₀ b₂⟩, Principal-Value Cancellation, and T₂ Closure -/

/-- Vanishing of the `δ(k + q) δ(p' + q')` pairing in equation (61) (`arxiv-v1.tex:511, 515`). -/
theorem b2_contraction_pair1_eq_zero (Ω₀ : ℝ) (ePar p p' q' : Fin 3 → ℝ)
    (sp sp' sq' : Polarity) (hp : p = p' + q') (hpq' : p' + q' = 0) :
    couplingCoeff Ω₀ ePar p p' q' sp sp' sq' = 0 := by rw [hp, hpq', couplingCoeff_zero_left]

/-- Evaluation of the two Gaussian contractions `(p', q', s_{p'}, s_{q'}) = (-q, k, s_q, s)` and
`(k, -q, s, s_q)` on `k = p + q` (`arxiv-v1.tex:498-526`, equations (59)–(62)): both nested
frequency mismatches `Ω_{k,p'q'q}` vanish, reducing the kernel to `secularKernel Ω t`. -/
theorem b2_contraction_pair23_eq (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ) (hk : k = p + q)
    {ωk ωp ωq : ℝ} {s sp sq : Polarity}
    (hΩ : freqMismatch ωk ωp ωq s sp sq ≠ 0) (q_k q_q : ℂ) (t : ℝ) :
    let Ω := freqMismatch ωk ωp ωq s sp sq
    let Ω1 := freqMismatch ωk (-ωq) ωk s sq s - sq.toReal * ωq
    let Ω2 := freqMismatch ωk ωk (-ωq) s s sq - sq.toReal * ωq
    ((-q) + k = p ∧ k + (-q) = p) ∧ Ω1 = 0 ∧ Ω2 = 0 ∧
      2 * (couplingCoeff Ω₀ ePar k p q s sp sq : ℂ) *
          (couplingCoeff Ω₀ ePar p (-q) k sp sq s : ℂ) * (q_k * q_q) *
          ((phaseDelta Ω1 t - phaseDelta Ω t) / (Complex.I * ((Ω1 - Ω : ℝ) : ℂ))) +
        2 * (couplingCoeff Ω₀ ePar k p q s sp sq : ℂ) *
          (couplingCoeff Ω₀ ePar p k (-q) sp s sq : ℂ) * (q_k * q_q) *
          ((phaseDelta Ω2 t - phaseDelta Ω t) / (Complex.I * ((Ω2 - Ω : ℝ) : ℂ))) =
        4 * (couplingCoeff Ω₀ ePar k p q s sp sq : ℂ) *
          (couplingCoeff Ω₀ ePar p (-q) k sp sq s : ℂ) * (q_k * q_q) * secularKernel Ω t := by
  intro Ω Ω1 Ω2
  have hΩ1 : Ω1 = 0 := by dsimp only [Ω1]; rw [freqMismatch_def]; ring
  have hΩ2 : Ω2 = 0 := by dsimp only [Ω2]; rw [freqMismatch_def]; ring
  refine ⟨⟨by rw [hk]; abel, by rw [hk]; abel⟩, hΩ1, hΩ2, ?_⟩
  rw [hΩ1, hΩ2, couplingCoeff_swap_pq Ω₀ ePar p (-q) k sp sq s,
    secularKernel_of_ne_zero (show Ω ≠ 0 from hΩ) t]
  have hΩc : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ
  push_cast; field_simp [Complex.I_ne_zero, hΩc]; ring

/-- Conjugate symmetry `K(-X, t) = star (K(X, t))` of the secular kernel. -/
theorem secularKernel_neg_eq_star (X t : ℝ) : secularKernel (-X) t = star (secularKernel X t) := by
  by_cases hX : X = 0
  · subst hX; rw [neg_zero, secularKernel_zero_left]; simp
  · rw [secularKernel_of_ne_zero (neg_ne_zero.mpr hX) t, secularKernel_of_ne_zero hX t,
      phaseDelta_neg X t, phaseDelta_zero_left]
    simp only [Complex.star_def, map_div₀, map_sub, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.ofReal_neg]
    field_simp [Complex.I_ne_zero, (by exact_mod_cast hX : (X : ℂ) ≠ 0)]

/-- Exact cancellation of the imaginary Cauchy principal-value parts between `X` and `-X`
(`arxiv-v1.tex:518-531`, equation (62)): `(1 / t) (K(X, t) + K(-X, t)) = 2 π fejerSincKernel(t, X)`.
-/
theorem secularKernel_add_neg {X t : ℝ} (ht : 0 < t) (hX : X ≠ 0) :
    ((1 / t : ℝ) : ℂ) * (secularKernel X t + secularKernel (-X) t) =
      ((2 * Real.pi * ProbabilityTheory.fejerSincKernel t X : ℝ) : ℂ) := by
  have h1 := inv_mul_secularKernel_eq ht hX
  have h2 := inv_mul_secularKernel_eq ht (neg_ne_zero.mpr hX)
  have hfejer : ProbabilityTheory.fejerSincKernel t (-X) =
      ProbabilityTheory.fejerSincKernel t X := by
    rw [ProbabilityTheory.fejerSincKernel_eq_one_sub_cos_div ht.ne' (neg_ne_zero.mpr hX),
      ProbabilityTheory.fejerSincKernel_eq_one_sub_cos_div ht.ne' hX, mul_neg, Real.cos_neg,
      neg_sq]
  have him : ((-X) * t - Real.sin ((-X) * t)) / (t * (-X) ^ 2) =
      -((X * t - Real.sin (X * t)) / (t * X ^ 2)) := by rw [neg_mul, Real.sin_neg, neg_sq]; ring
  rw [hfejer, him] at h2
  rw [show ((1 / t : ℝ) : ℂ) = 1 / (t : ℂ) by push_cast; rfl, mul_add, h1, h2]; push_cast; ring

/-- Symmetry of the `k` and `k' = -k` secular contributions under `(p, q) ↦ (-p, -q)`
(`arxiv-v1.tex:518-532`, equation (62)). -/
theorem b2_k_add_neg_k_eq (Ω₀ : ℝ) (ePar k p q : Fin 3 → ℝ)
    (ωk ωp ωq : ℝ) (s sp sq : Polarity) (q_k q_q : ℂ) (t : ℝ) :
    let Ω := freqMismatch ωk ωp ωq s sp sq
    4 * (couplingCoeff Ω₀ ePar (-k) (-p) (-q) s sp sq : ℂ) *
        (couplingCoeff Ω₀ ePar (-p) (-(-q)) (-k) sp sq s : ℂ) * (q_k * q_q) *
        secularKernel (freqMismatch (-ωk) (-ωp) (-ωq) s sp sq) t +
      4 * (couplingCoeff Ω₀ ePar k p q s sp sq : ℂ) *
        (couplingCoeff Ω₀ ePar p (-q) k sp sq s : ℂ) * (q_k * q_q) * secularKernel Ω t =
      4 * (couplingCoeff Ω₀ ePar k p q s sp sq : ℂ) *
        (couplingCoeff Ω₀ ePar p (-q) k sp sq s : ℂ) * (q_k * q_q) *
        (secularKernel Ω t + secularKernel (-Ω) t) := by
  intro Ω
  rw [couplingCoeff_neg_all Ω₀ ePar k p q s sp sq,
    couplingCoeff_neg_all Ω₀ ePar p (-q) k sp sq s, freqMismatch_neg_triad]; ring

/-- Second asymptotic closure at time `T₂` (`arxiv-v1.tex:534-540`, equation (63)). -/
theorem secular_closure_T2_eq {dT2_q secularB1 secularB2 : ℂ} {R : ℝ → ℂ}
    (hR : Tendsto (fun t : ℝ ↦ ((1 / t : ℝ) : ℂ) * R t) atTop (𝓝 (secularB1 + secularB2)))
    (hbdd : ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ‖-(t : ℂ) * dT2_q + R t‖ ≤ C) :
    dT2_q - (secularB1 + secularB2) = 0 ∧ dT2_q = secularB1 + secularB2 := by
  have h0 : Tendsto (fun t : ℝ ↦ ((1 / t : ℝ) : ℂ) * R t - (secularB1 + secularB2))
      atTop (𝓝 0) := by simpa using hR.sub_const (secularB1 + secularB2)
  have hsub_lim : Tendsto (fun t : ℝ ↦
      ((1 / t : ℝ) : ℂ) * (R t - (t : ℂ) * (secularB1 + secularB2))) atTop (𝓝 0) := by
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast; field_simp [htc]
  obtain ⟨C, hC⟩ := hbdd
  have hzero := firstClosure_T1_eq_zero hsub_lim ⟨C, hC.mono fun t ht ↦ by
    rwa [show -(t : ℂ) * (dT2_q - (secularB1 + secularB2)) +
      (R t - (t : ℂ) * (secularB1 + secularB2)) = -(t : ℂ) * dT2_q + R t by ring]⟩
  exact ⟨hzero, sub_eq_zero.mp hzero⟩

/-! ### 5. Triangle Geometry, Kinetic Equation (Eq. 64), Erratum, and Conservation Laws -/

/-- Squared scalar triple product of perpendicular projections (`arxiv-v1.tex:543-548`): for a
unit axis `ePar ⬝ᵥ ePar = 1`, `(ePar · (p_⊥ × q_⊥))² = p_⊥² q_⊥² - (p_⊥ · q_⊥)²`. -/
theorem cross_perp_sq_eq_triAreaSq {ePar : Fin 3 → ℝ} (he : ePar ⬝ᵥ ePar = 1) (p q : Fin 3 → ℝ) :
    (ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) ^ 2 =
      waveNumberSq (kPerpVec ePar p) * waveNumberSq (kPerpVec ePar q) -
        (kPerpVec ePar p ⬝ᵥ kPerpVec ePar q) ^ 2 := by
  set u := kPerpVec ePar p; set v := kPerpVec ePar q
  have hu : u ⬝ᵥ ePar = 0 := kPerpVec_dot_ePar he p
  have hv : v ⬝ᵥ ePar = 0 := kPerpVec_dot_ePar he q
  have hgram : (ePar ⬝ᵥ (u ⨯₃ v)) ^ 2 - (ePar ⬝ᵥ ePar) * ((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) +
      (u ⬝ᵥ ePar) * ((u ⬝ᵥ ePar) * (v ⬝ᵥ v) - (u ⬝ᵥ v) * (v ⬝ᵥ ePar)) -
      (v ⬝ᵥ ePar) * ((u ⬝ᵥ ePar) * (u ⬝ᵥ v) - (u ⬝ᵥ u) * (v ⬝ᵥ ePar)) = 0 := by
    simp [dotProduct, cross_apply, Fin.sum_univ_three]; ring
  rw [he, hu, hv] at hgram; rw [waveNumberSq_def, waveNumberSq_def]; linarith

/-- Triangle area invariance on `k_⊥ = p_⊥ + q_⊥` (`arxiv-v1.tex:543-548`). -/
theorem triAreaSq_symm_add (ePar k p q : Fin 3 → ℝ)
    (hvec : kPerpVec ePar k = kPerpVec ePar p + kPerpVec ePar q) :
    (ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) ^ 2 =
        (ePar ⬝ᵥ (kPerpVec ePar k ⨯₃ kPerpVec ePar q)) ^ 2 ∧
      (ePar ⬝ᵥ (kPerpVec ePar k ⨯₃ kPerpVec ePar q)) ^ 2 =
        (ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar k)) ^ 2 := by
  have hkq : kPerpVec ePar k ⨯₃ kPerpVec ePar q = kPerpVec ePar p ⨯₃ kPerpVec ePar q := by
    rw [hvec, map_add, LinearMap.add_apply, cross_self, add_zero]
  have hpk : kPerpVec ePar p ⨯₃ kPerpVec ePar k = kPerpVec ePar p ⨯₃ kPerpVec ePar q := by
    rw [hvec, map_add, cross_self, zero_add]
  rw [hkq, hpk]; exact ⟨rfl, rfl⟩

/-- Non-vacuous existence of `θ_k ∈ [0, π]` satisfying `cos θ_k = -(p_⊥ · q_⊥) / (p_⊥ q_⊥)`
(`arxiv-v1.tex:548`). -/
theorem exists_oppositeAngle_perp {ePar p q : Fin 3 → ℝ} (he : ePar ⬝ᵥ ePar = 1)
    (hp : 0 < kPerp ePar p) (hq : 0 < kPerp ePar q) :
    ∃ θ_k ∈ Set.Icc (0 : ℝ) Real.pi,
      Real.cos θ_k = -(kPerpVec ePar p ⬝ᵥ kPerpVec ePar q) / (kPerp ePar p * kPerp ePar q) := by
  have harea := cross_perp_sq_eq_triAreaSq he p q
  rw [← kPerp_sq, ← kPerp_sq] at harea
  have hsq : (-(kPerpVec ePar p ⬝ᵥ kPerpVec ePar q)) ^ 2 ≤ (kPerp ePar p * kPerp ePar q) ^ 2 := by
    rw [neg_sq]; nlinarith [sq_nonneg (ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q))]
  have hprod_pos : 0 < kPerp ePar p * kPerp ePar q := mul_pos hp hq
  obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' hsq hprod_pos.le
  exact ⟨Real.arccos (-(kPerpVec ePar p ⬝ᵥ kPerpVec ePar q) / (kPerp ePar p * kPerp ePar q)),
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩,
    Real.cos_arccos ((le_div_iff₀ hprod_pos).mpr (by linarith))
      ((div_le_iff₀ hprod_pos).mpr (by linarith))⟩

private lemma inertialFreq_ne_zero_of_kPerp_pos {Ω₀ : ℝ} {ePar v : Fin 3 → ℝ}
    (he : ePar ⬝ᵥ ePar = 1) (hΩ : Ω₀ ≠ 0) (hvPar : kPar ePar v ≠ 0) (hv : 0 < kPerp ePar v) :
    inertialFreq Ω₀ ePar v ≠ 0 := by
  rw [inertialFreq_def]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hΩ) hvPar)
    (waveNumber_pos_of_kPerp_pos he hv).ne'

private lemma couplingCoeff_of_inertialFreq_ne_zero {Ω₀ : ℝ} {ePar v u w : Fin 3 → ℝ}
    (hωv : inertialFreq Ω₀ ePar v ≠ 0) (sv su sw : Polarity) :
    couplingCoeff Ω₀ ePar v u w sv su sw =
      sv.toReal * su.toReal * sw.toReal * ((ePar ⬝ᵥ (kPerpVec ePar u ⨯₃ kPerpVec ePar w)) /
        (8 * kPerp ePar v * kPerp ePar u * kPerp ePar w)) *
        (sw.toReal * kPerp ePar w - su.toReal * kPerp ePar u) *
        (sv.toReal * kPerp ePar v + su.toReal * kPerp ePar u + sw.toReal * kPerp ePar w) := by
  rw [couplingCoeff_def]
  set Q := (ePar ⬝ᵥ (kPerpVec ePar u ⨯₃ kPerpVec ePar w)) /
    (8 * kPerp ePar v * kPerp ePar u * kPerp ePar w)
  have h1 : inertialFreq Ω₀ ePar v * Q * (su.toReal * sw.toReal) *
      ((sw.toReal * kPerp ePar w - su.toReal * kPerp ePar u) /
        (sv.toReal * inertialFreq Ω₀ ePar v)) *
      (sv.toReal * kPerp ePar v + su.toReal * kPerp ePar u + sw.toReal * kPerp ePar w) =
    (inertialFreq Ω₀ ePar v / (sv.toReal * inertialFreq Ω₀ ePar v)) *
      (su.toReal * sw.toReal * Q * (sw.toReal * kPerp ePar w - su.toReal * kPerp ePar u) *
        (sv.toReal * kPerp ePar v + su.toReal * kPerp ePar u + sw.toReal * kPerp ePar w)) := by ring
  have h2 : inertialFreq Ω₀ ePar v / (sv.toReal * inertialFreq Ω₀ ePar v) = sv.toReal := by
    rw [div_eq_iff (mul_ne_zero sv.toReal_ne_zero hωv)]
    linear_combination -inertialFreq Ω₀ ePar v * sv.toReal_sq
  rw [h1, h2]; ring

private lemma couplingCoeff_cyclic_aniso {Ω₀ : ℝ} {ePar k p q : Fin 3 → ℝ}
    (he : ePar ⬝ᵥ ePar = 1) (hΩ : Ω₀ ≠ 0) (s sp sq : Polarity) (hvec : k = p + q)
    (hω : freqMismatch (anisoInertialFreq Ω₀ ePar k) (anisoInertialFreq Ω₀ ePar p)
      (anisoInertialFreq Ω₀ ePar q) s sp sq = 0)
    (hkPar : kPar ePar k ≠ 0) (hpPar : kPar ePar p ≠ 0)
    (hk : 0 < kPerp ePar k) (hp : 0 < kPerp ePar p) (hq : 0 < kPerp ePar q) :
    couplingCoeff Ω₀ ePar p (-q) k sp sq s =
      -((sp.toReal * anisoInertialFreq Ω₀ ePar p) /
        (s.toReal * anisoInertialFreq Ω₀ ePar k)) * couplingCoeff Ω₀ ePar k p q s sp sq := by
  have hωk_iso := inertialFreq_ne_zero_of_kPerp_pos he hΩ hkPar hk
  have hωp_iso := inertialFreq_ne_zero_of_kPerp_pos he hΩ hpPar hp
  set sωk := s.toReal * anisoInertialFreq Ω₀ ePar k
  set spωp := sp.toReal * anisoInertialFreq Ω₀ ePar p
  have hωk_aniso : sωk ≠ 0 := by
    dsimp only [sωk]; rw [anisoInertialFreq_def]
    exact mul_ne_zero s.toReal_ne_zero
      (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hΩ) hkPar) hk.ne')
  have hωp_aniso : spωp ≠ 0 := by
    dsimp only [spωp]; rw [anisoInertialFreq_def]
    exact mul_ne_zero sp.toReal_ne_zero
      (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hΩ) hpPar) hp.ne')
  have hω' := hω; rw [freqMismatch_def] at hω'
  have hratio := convTriad_aniso_ratio_eq hΩ ePar k p q s sp sq hω' hvec hkPar hpPar hk hp hq
  have hdiff : s.toReal * kPerp ePar k - sq.toReal * kPerp ePar q =
      -(spωp / sωk) * (sq.toReal * kPerp ePar q - sp.toReal * kPerp ePar p) := by
    have hmul := (div_eq_div_iff hωk_aniso hωp_aniso).mp (hratio.trans (neg_div _ _).symm)
    field_simp [hωk_aniso]; linear_combination hmul
  have htriple : ePar ⬝ᵥ (kPerpVec ePar (-q) ⨯₃ kPerpVec ePar k) =
      ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q) := by
    rw [kPerpVec_neg, hvec, kPerpVec_add, map_neg, LinearMap.neg_apply, map_add, cross_self,
      add_zero, ← cross_anticomm, neg_neg]
  rw [couplingCoeff_of_inertialFreq_ne_zero hωp_iso,
    couplingCoeff_of_inertialFreq_ne_zero hωk_iso, kPerp_neg, htriple, hdiff]; ring

/-- Triadic collision integrand of the anisotropic inertial wave kinetic equation
(`arxiv-v1.tex:542-548`, corrected equation (64)). -/
noncomputable def kineticTriadIntegrand (ε Ω₀ : ℝ) (ePar : Fin 3 → ℝ)
    (e : (Fin 3 → ℝ) → Polarity → ℝ) (k p q : Fin 3 → ℝ) (s sp sq : Polarity) : ℝ :=
  (Real.pi * ε ^ 2 / (16 * (s.toReal * anisoInertialFreq Ω₀ ePar k))) *
    ((ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) ^ 2 /
      (kPerp ePar k * kPerp ePar p * kPerp ePar q) ^ 2) *
    (sp.toReal * kPerp ePar p - sq.toReal * kPerp ePar q) ^ 2 *
    (s.toReal * kPerp ePar k + sp.toReal * kPerp ePar p + sq.toReal * kPerp ePar q) ^ 2 *
    (s.toReal * anisoInertialFreq Ω₀ ePar k * e p sp * e q sq -
      sp.toReal * anisoInertialFreq Ω₀ ePar p * e k s * e q sq -
      sq.toReal * anisoInertialFreq Ω₀ ePar q * e k s * e p sp)

theorem kineticTriadIntegrand_def (ε Ω₀ : ℝ) (ePar : Fin 3 → ℝ)
    (e : (Fin 3 → ℝ) → Polarity → ℝ) (k p q : Fin 3 → ℝ) (s sp sq : Polarity) :
    kineticTriadIntegrand ε Ω₀ ePar e k p q s sp sq =
      (Real.pi * ε ^ 2 / (16 * (s.toReal * anisoInertialFreq Ω₀ ePar k))) *
        ((ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) ^ 2 /
          (kPerp ePar k * kPerp ePar p * kPerp ePar q) ^ 2) *
        (sp.toReal * kPerp ePar p - sq.toReal * kPerp ePar q) ^ 2 *
        (s.toReal * kPerp ePar k + sp.toReal * kPerp ePar p + sq.toReal * kPerp ePar q) ^ 2 *
        (s.toReal * anisoInertialFreq Ω₀ ePar k * e p sp * e q sq -
          sp.toReal * anisoInertialFreq Ω₀ ePar p * e k s * e q sq -
          sq.toReal * anisoInertialFreq Ω₀ ePar q * e k s * e p sp) := rfl

/-- Reduction of the symmetrized `T₂` closure integrand (equation (63), `arxiv-v1.tex:535-540`) to
`kineticTriadIntegrand` on the anisotropic resonant manifold. -/
theorem kineticEquation_eq_kineticTriadIntegrand {ε Ω₀ : ℝ} {ePar k p q : Fin 3 → ℝ}
    (he : ePar ⬝ᵥ ePar = 1) (hΩ : Ω₀ ≠ 0) (e : (Fin 3 → ℝ) → Polarity → ℝ)
    (s sp sq : Polarity) (hvec : k = p + q)
    (hω : freqMismatch (anisoInertialFreq Ω₀ ePar k) (anisoInertialFreq Ω₀ ePar p)
      (anisoInertialFreq Ω₀ ePar q) s sp sq = 0)
    (hkPar : kPar ePar k ≠ 0) (hpPar : kPar ePar p ≠ 0) (hqPar : kPar ePar q ≠ 0)
    (hk : 0 < kPerp ePar k) (hp : 0 < kPerp ePar p) (hq : 0 < kPerp ePar q) :
    ε ^ 2 * (4 * Real.pi * couplingCoeff Ω₀ ePar k p q s sp sq ^ 2 * e p sp * e q sq +
        4 * Real.pi * couplingCoeff Ω₀ ePar k p q s sp sq *
          couplingCoeff Ω₀ ePar p (-q) k sp sq s * e k s * e q sq +
        4 * Real.pi * couplingCoeff Ω₀ ePar k q p s sq sp *
          couplingCoeff Ω₀ ePar q (-p) k sq sp s * e k s * e p sp) =
      kineticTriadIntegrand ε Ω₀ ePar e k p q s sp sq := by
  have hcyc_p := couplingCoeff_cyclic_aniso he hΩ s sp sq hvec hω hkPar hpPar hk hp hq
  have hω_qp : freqMismatch (anisoInertialFreq Ω₀ ePar k) (anisoInertialFreq Ω₀ ePar q)
      (anisoInertialFreq Ω₀ ePar p) s sq sp = 0 := by rw [freqMismatch_def] at hω ⊢; linarith
  have hcyc_q := couplingCoeff_cyclic_aniso he hΩ s sq sp (by rw [hvec, add_comm]) hω_qp hkPar
    hqPar hk hq hp
  have hωk_iso := inertialFreq_ne_zero_of_kPerp_pos he hΩ hkPar hk
  have hωk_ne : anisoInertialFreq Ω₀ ePar k ≠ 0 := by
    rw [anisoInertialFreq_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hΩ) hkPar) hk.ne'
  have hL_sq : couplingCoeff Ω₀ ePar k p q s sp sq ^ 2 =
      ((ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) ^ 2 /
        (64 * (kPerp ePar k * kPerp ePar p * kPerp ePar q) ^ 2)) *
        (sp.toReal * kPerp ePar p - sq.toReal * kPerp ePar q) ^ 2 *
        (s.toReal * kPerp ePar k + sp.toReal * kPerp ePar p + sq.toReal * kPerp ePar q) ^ 2 := by
    rw [couplingCoeff_of_inertialFreq_ne_zero hωk_iso]
    have h1 : (s.toReal * sp.toReal * sq.toReal * ((ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) /
        (8 * kPerp ePar k * kPerp ePar p * kPerp ePar q)) *
        (sq.toReal * kPerp ePar q - sp.toReal * kPerp ePar p) *
        (s.toReal * kPerp ePar k + sp.toReal * kPerp ePar p + sq.toReal * kPerp ePar q)) ^ 2 =
      (s.toReal ^ 2 * sp.toReal ^ 2 * sq.toReal ^ 2) *
        (((ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) ^ 2 /
          (64 * (kPerp ePar k * kPerp ePar p * kPerp ePar q) ^ 2)) *
          (sp.toReal * kPerp ePar p - sq.toReal * kPerp ePar q) ^ 2 *
          (s.toReal * kPerp ePar k + sp.toReal * kPerp ePar p + sq.toReal * kPerp ePar q) ^ 2) := by
      ring
    rw [h1, s.toReal_sq, sp.toReal_sq, sq.toReal_sq]; ring
  rw [hcyc_p, hcyc_q, couplingCoeff_swap_pq Ω₀ ePar k p q s sp sq]
  set sωk := s.toReal * anisoInertialFreq Ω₀ ePar k
  have hsωk_ne : sωk ≠ 0 := mul_ne_zero s.toReal_ne_zero hωk_ne
  rw [kineticTriadIntegrand_def, show s.toReal * anisoInertialFreq Ω₀ ePar k = sωk from rfl]
  have hcomb : ε ^ 2 * (4 * Real.pi * couplingCoeff Ω₀ ePar k p q s sp sq ^ 2 * e p sp * e q sq +
        4 * Real.pi * couplingCoeff Ω₀ ePar k p q s sp sq *
          (-(sp.toReal * anisoInertialFreq Ω₀ ePar p / sωk) *
            couplingCoeff Ω₀ ePar k p q s sp sq) * e k s * e q sq +
        4 * Real.pi * couplingCoeff Ω₀ ePar k p q s sp sq *
          (-(sq.toReal * anisoInertialFreq Ω₀ ePar q / sωk) *
            couplingCoeff Ω₀ ePar k p q s sp sq) * e k s * e p sp) =
      (4 * Real.pi * ε ^ 2 / sωk) * couplingCoeff Ω₀ ePar k p q s sp sq ^ 2 *
        (sωk * e p sp * e q sq - sp.toReal * anisoInertialFreq Ω₀ ePar p * e k s * e q sq -
          sq.toReal * anisoInertialFreq Ω₀ ePar q * e k s * e p sp) := by field_simp [hsωk_ne]; ring
  rw [hcomb, hL_sq]; field_simp [hsωk_ne, hk.ne', hp.ne', hq.ne']; ring

/-- Anisotropic inertial wave kinetic equation integrand (`arxiv-v1.tex:535-548`, equation (63) to
corrected equation (64)). -/
theorem kineticEquation_integrand_eq {ε Ω₀ θ_k : ℝ} {ePar k p q : Fin 3 → ℝ}
    (he : ePar ⬝ᵥ ePar = 1) (hΩ : Ω₀ ≠ 0) (e : (Fin 3 → ℝ) → Polarity → ℝ)
    (s sp sq : Polarity) (hvec : k = p + q)
    (hω : freqMismatch (anisoInertialFreq Ω₀ ePar k) (anisoInertialFreq Ω₀ ePar p)
      (anisoInertialFreq Ω₀ ePar q) s sp sq = 0)
    (hkPar : kPar ePar k ≠ 0) (hpPar : kPar ePar p ≠ 0) (hqPar : kPar ePar q ≠ 0)
    (hk : 0 < kPerp ePar k) (hp : 0 < kPerp ePar p) (hq : 0 < kPerp ePar q)
    (hθ : Real.cos θ_k = -(kPerpVec ePar p ⬝ᵥ kPerpVec ePar q) / (kPerp ePar p * kPerp ePar q)) :
    ε ^ 2 * (4 * Real.pi * couplingCoeff Ω₀ ePar k p q s sp sq ^ 2 * e p sp * e q sq +
        4 * Real.pi * couplingCoeff Ω₀ ePar k p q s sp sq *
          couplingCoeff Ω₀ ePar p (-q) k sp sq s * e k s * e q sq +
        4 * Real.pi * couplingCoeff Ω₀ ePar k q p s sq sp *
          couplingCoeff Ω₀ ePar q (-p) k sq sp s * e k s * e p sp) =
      (Real.pi * ε ^ 2 / (16 * (s.toReal * anisoInertialFreq Ω₀ ePar k))) *
        (Real.sin θ_k / kPerp ePar k) ^ 2 *
        (sp.toReal * kPerp ePar p - sq.toReal * kPerp ePar q) ^ 2 *
        (s.toReal * kPerp ePar k + sp.toReal * kPerp ePar p + sq.toReal * kPerp ePar q) ^ 2 *
        (s.toReal * anisoInertialFreq Ω₀ ePar k * e p sp * e q sq -
          sp.toReal * anisoInertialFreq Ω₀ ePar p * e k s * e q sq -
          sq.toReal * anisoInertialFreq Ω₀ ePar q * e k s * e p sp) := by
  rw [kineticEquation_eq_kineticTriadIntegrand he hΩ e s sp sq hvec hω hkPar hpPar hqPar hk hp hq,
    kineticTriadIntegrand_def]
  have hsin_sq : (Real.sin θ_k / kPerp ePar k) ^ 2 =
      (ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) ^ 2 /
        (kPerp ePar k * kPerp ePar p * kPerp ePar q) ^ 2 := by
    have htrig : Real.sin θ_k ^ 2 = 1 - Real.cos θ_k ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ_k]
    have harea := cross_perp_sq_eq_triAreaSq he p q
    rw [← kPerp_sq, ← kPerp_sq] at harea
    rw [div_pow, htrig, hθ, harea]; field_simp [hk.ne', hp.ne', hq.ne']
  rw [hsin_sq]

/-- Rayleigh–Jeans equipartition vanishing (`arxiv-v1.tex:542-547`): when `e_k = e_p = e_q = c`,
`kineticTriadIntegrand` vanishes on `s ω_k - s_p ω_p - s_q ω_q = 0`. -/
theorem kineticTriadIntegrand_equipartition (ε Ω₀ c : ℝ) (ePar : Fin 3 → ℝ)
    (e : (Fin 3 → ℝ) → Polarity → ℝ) (k p q : Fin 3 → ℝ) (s sp sq : Polarity)
    (hω : freqMismatch (anisoInertialFreq Ω₀ ePar k) (anisoInertialFreq Ω₀ ePar p)
      (anisoInertialFreq Ω₀ ePar q) s sp sq = 0)
    (hek : e k s = c) (hep : e p sp = c) (heq : e q sq = c) :
    kineticTriadIntegrand ε Ω₀ ePar e k p q s sp sq = 0 := by
  rw [kineticTriadIntegrand_def, hek, hep, heq]; rw [freqMismatch_def] at hω
  rw [show s.toReal * anisoInertialFreq Ω₀ ePar k * c * c -
      sp.toReal * anisoInertialFreq Ω₀ ePar p * c * c -
      sq.toReal * anisoInertialFreq Ω₀ ePar q * c * c = 0 by linear_combination c ^ 2 * hω,
    mul_zero]

/-- Explicit non-degenerate strongly anisotropic counterexample to the printed `+` signs in
equation (64) (`arxiv-v1.tex:543-546`) on `k = (30, 40, 5)`, `p = (30, 0, -3)`, `q = (0, 40, 8)`. -/
theorem counterexample_eq64_sign :
    let ePar : Fin 3 → ℝ := ![0, 0, 1]
    let k : Fin 3 → ℝ := ![30, 40, 5]
    let p : Fin 3 → ℝ := ![30, 0, -3]
    let q : Fin 3 → ℝ := ![0, 40, 8]
    let e : (Fin 3 → ℝ) → Polarity → ℝ := fun _ _ ↦ 1
    let θ_k : ℝ := Real.pi / 2
    k = p + q ∧
      freqMismatch (anisoInertialFreq 1 ePar k) (anisoInertialFreq 1 ePar p)
        (anisoInertialFreq 1 ePar q) .pos .pos .pos = 0 ∧
      |kPar ePar k| < kPerp ePar k ∧ |kPar ePar p| < kPerp ePar p ∧
      |kPar ePar q| < kPerp ePar q ∧
      Real.cos θ_k = -(kPerpVec ePar p ⬝ᵥ kPerpVec ePar q) / (kPerp ePar p * kPerp ePar q) ∧
      couplingCoeff 1 ePar k p q .pos .pos .pos ≠ 0 ∧
      (1 : ℝ) ^ 2 * (4 * Real.pi * couplingCoeff 1 ePar k p q .pos .pos .pos ^ 2 *
          e p .pos * e q .pos +
        4 * Real.pi * couplingCoeff 1 ePar k p q .pos .pos .pos *
          couplingCoeff 1 ePar p (-q) k .pos .pos .pos * e k .pos * e q .pos +
        4 * Real.pi * couplingCoeff 1 ePar k q p .pos .pos .pos *
          couplingCoeff 1 ePar q (-p) k .pos .pos .pos * e k .pos * e p .pos) ≠
      (Real.pi * (1 : ℝ) ^ 2 / (16 * (Polarity.pos.toReal * anisoInertialFreq 1 ePar k))) *
        (Real.sin θ_k / kPerp ePar k) ^ 2 *
        (Polarity.pos.toReal * kPerp ePar p - Polarity.pos.toReal * kPerp ePar q) ^ 2 *
        (Polarity.pos.toReal * kPerp ePar k + Polarity.pos.toReal * kPerp ePar p +
          Polarity.pos.toReal * kPerp ePar q) ^ 2 *
        (Polarity.pos.toReal * anisoInertialFreq 1 ePar k * e p .pos * e q .pos +
          Polarity.pos.toReal * anisoInertialFreq 1 ePar p * e k .pos * e q .pos +
          Polarity.pos.toReal * anisoInertialFreq 1 ePar q * e k .pos * e p .pos) := by
  intro ePar k p q e θ_k
  have he : ePar ⬝ᵥ ePar = 1 := by simp [ePar, dotProduct, Fin.sum_univ_three]
  have hvec : k = p + q := by ext i; fin_cases i <;> simp [k, p, q]; norm_num
  have hk_par : kPar ePar k = 5 := by rw [kPar_def]; simp [ePar, k, dotProduct, Fin.sum_univ_three]
  have hp_par : kPar ePar p = -3 := by rw [kPar_def]; simp [ePar, p, dotProduct, Fin.sum_univ_three]
  have hq_par : kPar ePar q = 8 := by rw [kPar_def]; simp [ePar, q, dotProduct, Fin.sum_univ_three]
  have hkp_k : kPerpVec ePar k = ![30, 40, 0] := by
    rw [kPerpVec_def, hk_par]; ext i; fin_cases i <;> simp [ePar, k]
  have hkp_p : kPerpVec ePar p = ![30, 0, 0] := by
    rw [kPerpVec_def, hp_par]; ext i; fin_cases i <;> simp [ePar, p]
  have hkp_q : kPerpVec ePar q = ![0, 40, 0] := by
    rw [kPerpVec_def, hq_par]; ext i; fin_cases i <;> simp [ePar, q]
  have hk_perp : kPerp ePar k = 50 := by
    rw [kPerp_def, hkp_k, waveNumberSq_def]
    have h1 : (![30, 40, 0] : Fin 3 → ℝ) ⬝ᵥ ![30, 40, 0] = 50 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three]; norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hp_perp : kPerp ePar p = 30 := by
    rw [kPerp_def, hkp_p, waveNumberSq_def]
    have h1 : (![30, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![30, 0, 0] = 30 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three]; norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hq_perp : kPerp ePar q = 40 := by
    rw [kPerp_def, hkp_q, waveNumberSq_def]
    have h1 : (![0, 40, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 40, 0] = 40 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three]; norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hωk : anisoInertialFreq 1 ePar k = 1 / 5 := by
    rw [anisoInertialFreq_def, hk_par, hk_perp]; norm_num
  have hωp : anisoInertialFreq 1 ePar p = -1 / 5 := by
    rw [anisoInertialFreq_def, hp_par, hp_perp]; norm_num
  have hωq : anisoInertialFreq 1 ePar q = 2 / 5 := by
    rw [anisoInertialFreq_def, hq_par, hq_perp]; norm_num
  have hω : freqMismatch (anisoInertialFreq 1 ePar k) (anisoInertialFreq 1 ePar p)
      (anisoInertialFreq 1 ePar q) .pos .pos .pos = 0 := by
    rw [freqMismatch_def, hωk, hωp, hωq, Polarity.toReal_pos]; norm_num
  have hθ : Real.cos θ_k = -(kPerpVec ePar p ⬝ᵥ kPerpVec ePar q) /
      (kPerp ePar p * kPerp ePar q) := by
    simp [θ_k, hkp_p, hkp_q, hp_perp, hq_perp, dotProduct, Fin.sum_univ_three]
  have hL_ne : couplingCoeff 1 ePar k p q .pos .pos .pos ≠ 0 := by
    rw [couplingCoeff_of_inertialFreq_ne_zero (inertialFreq_ne_zero_of_kPerp_pos he one_ne_zero
      (by rw [hk_par]; norm_num) (by rw [hk_perp]; norm_num))]
    have htr : ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q) = 1200 := by
      simp [ePar, hkp_p, hkp_q, cross_apply, dotProduct, Fin.sum_univ_three]; norm_num
    rw [htr, hk_perp, hp_perp, hq_perp, Polarity.toReal_pos]; norm_num
  refine ⟨hvec, hω, by rw [hk_par, hk_perp]; norm_num, by rw [hp_par, hp_perp]; norm_num,
    by rw [hq_par, hq_perp]; norm_num, hθ, hL_ne, ?_⟩
  have hlhs : (1 : ℝ) ^ 2 * (4 * Real.pi * couplingCoeff 1 ePar k p q .pos .pos .pos ^ 2 *
        e p .pos * e q .pos +
      4 * Real.pi * couplingCoeff 1 ePar k p q .pos .pos .pos *
        couplingCoeff 1 ePar p (-q) k .pos .pos .pos * e k .pos * e q .pos +
      4 * Real.pi * couplingCoeff 1 ePar k q p .pos .pos .pos *
        couplingCoeff 1 ePar q (-p) k .pos .pos .pos * e k .pos * e p .pos) = 0 := by
    rw [kineticEquation_eq_kineticTriadIntegrand he one_ne_zero e .pos .pos .pos hvec hω
      (by rw [hk_par]; norm_num) (by rw [hp_par]; norm_num) (by rw [hq_par]; norm_num)
      (by rw [hk_perp]; norm_num) (by rw [hp_perp]; norm_num) (by rw [hq_perp]; norm_num)]
    exact kineticTriadIntegrand_equipartition 1 1 1 ePar e k p q .pos .pos .pos hω rfl rfl rfl
  rw [hlhs]
  have hrhs_pos : 0 < (Real.pi * (1 : ℝ) ^ 2 /
        (16 * (Polarity.pos.toReal * anisoInertialFreq 1 ePar k))) *
      (Real.sin θ_k / kPerp ePar k) ^ 2 *
      (Polarity.pos.toReal * kPerp ePar p - Polarity.pos.toReal * kPerp ePar q) ^ 2 *
      (Polarity.pos.toReal * kPerp ePar k + Polarity.pos.toReal * kPerp ePar p +
        Polarity.pos.toReal * kPerp ePar q) ^ 2 *
      (Polarity.pos.toReal * anisoInertialFreq 1 ePar k * e p .pos * e q .pos +
        Polarity.pos.toReal * anisoInertialFreq 1 ePar p * e k .pos * e q .pos +
        Polarity.pos.toReal * anisoInertialFreq 1 ePar q * e k .pos * e p .pos) := by
    simp only [θ_k, Real.sin_pi_div_two, Polarity.toReal_pos, hωk, hωp, hωq,
      hk_perp, hp_perp, hq_perp, e]
    positivity
  exact hrhs_pos.ne

/-- Detailed triadic energy conservation on the anisotropic resonant manifold (`arxiv-v1.tex:543`):
for any symmetric spectrum `e (-v) pol = e v pol` on `k = p + q` with `s ω_k - s_p ω_p - s_q ω_q =
0`, `T(k, s; p, s_p; q, s_q) + T(p, s_p; k, s; -q, s_q) + T(q, s_q; -p, s_p; k, s) = 0`. -/
theorem kineticTriadIntegrand_energy_conservation (ε : ℝ) {Ω₀ : ℝ} (hΩ : Ω₀ ≠ 0)
    (ePar : Fin 3 → ℝ) (e : (Fin 3 → ℝ) → Polarity → ℝ)
    (hesymm : ∀ v pol, e (-v) pol = e v pol)
    (k p q : Fin 3 → ℝ) (s sp sq : Polarity) (hvec : k = p + q)
    (hω : freqMismatch (anisoInertialFreq Ω₀ ePar k) (anisoInertialFreq Ω₀ ePar p)
      (anisoInertialFreq Ω₀ ePar q) s sp sq = 0)
    (hkPar : kPar ePar k ≠ 0) (hpPar : kPar ePar p ≠ 0) (hqPar : kPar ePar q ≠ 0)
    (hk : 0 < kPerp ePar k) (hp : 0 < kPerp ePar p) (hq : 0 < kPerp ePar q) :
    kineticTriadIntegrand ε Ω₀ ePar e k p q s sp sq +
      kineticTriadIntegrand ε Ω₀ ePar e p k (-q) sp s sq +
      kineticTriadIntegrand ε Ω₀ ePar e q (-p) k sq sp s = 0 := by
  set sωk := s.toReal * anisoInertialFreq Ω₀ ePar k
  set spωp := sp.toReal * anisoInertialFreq Ω₀ ePar p
  set sqωq := sq.toReal * anisoInertialFreq Ω₀ ePar q
  have hωk_ne : sωk ≠ 0 := by
    dsimp only [sωk]; rw [anisoInertialFreq_def]
    exact mul_ne_zero s.toReal_ne_zero
      (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hΩ) hkPar) hk.ne')
  have hωp_ne : spωp ≠ 0 := by
    dsimp only [spωp]; rw [anisoInertialFreq_def]
    exact mul_ne_zero sp.toReal_ne_zero
      (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hΩ) hpPar) hp.ne')
  have hωq_ne : sqωq ≠ 0 := by
    dsimp only [sqωq]; rw [anisoInertialFreq_def]
    exact mul_ne_zero sq.toReal_ne_zero
      (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hΩ) hqPar) hq.ne')
  obtain ⟨htri1, htri2⟩ := triAreaSq_symm_add ePar k p q (by rw [hvec, kPerpVec_add])
  have htri_leg2 : (ePar ⬝ᵥ (kPerpVec ePar k ⨯₃ kPerpVec ePar (-q))) ^ 2 =
      (ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) ^ 2 := by
    rw [kPerpVec_neg, map_neg, dotProduct_neg, neg_sq, ← htri1]
  have htri_leg3 : (ePar ⬝ᵥ (kPerpVec ePar (-p) ⨯₃ kPerpVec ePar k)) ^ 2 =
      (ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) ^ 2 := by
    rw [kPerpVec_neg, map_neg, LinearMap.neg_apply, dotProduct_neg, neg_sq, ← htri2, ← htri1]
  have hω' := hω; rw [freqMismatch_def] at hω'
  have hratio_p := convTriad_aniso_ratio_eq hΩ ePar k p q s sp sq hω' hvec hkPar hpPar hk hp hq
  have hratio_q := convTriad_aniso_ratio_eq hΩ ePar k q p s sq sp (by linarith)
    (by rw [hvec, add_comm]) hkPar hqPar hk hq hp
  have hsq_p : (s.toReal * kPerp ePar k - sq.toReal * kPerp ePar q) ^ 2 =
      (spωp / sωk) ^ 2 * (sp.toReal * kPerp ePar p - sq.toReal * kPerp ePar q) ^ 2 := by
    have hmul := (div_eq_div_iff hωk_ne hωp_ne).mp (hratio_p.trans (neg_div _ _).symm)
    field_simp [hωk_ne]; linear_combination -congr_arg (fun x ↦ x ^ 2) hmul
  have hsq_q : (sp.toReal * kPerp ePar p - s.toReal * kPerp ePar k) ^ 2 =
      (sqωq / sωk) ^ 2 * (sp.toReal * kPerp ePar p - sq.toReal * kPerp ePar q) ^ 2 := by
    have hmul := (div_eq_div_iff hωk_ne hωq_ne).mp (hratio_q.trans (neg_div _ _).symm)
    field_simp [hωk_ne]; linear_combination -congr_arg (fun x ↦ x ^ 2) hmul
  simp only [kineticTriadIntegrand_def, kPerp_neg, anisoInertialFreq_neg]
  rw [hesymm q sq, hesymm p sp, htri_leg2, htri_leg3,
    show s.toReal * anisoInertialFreq Ω₀ ePar k = sωk from rfl,
    show sp.toReal * anisoInertialFreq Ω₀ ePar p = spωp from rfl,
    show sq.toReal * anisoInertialFreq Ω₀ ePar q = sqωq from rfl,
    show sp.toReal * -anisoInertialFreq Ω₀ ePar p = -spωp by ring,
    show sq.toReal * -anisoInertialFreq Ω₀ ePar q = -sqωq by ring, hsq_p, hsq_q]
  field_simp [hωk_ne, hωp_ne, hωq_ne, hk.ne', hp.ne', hq.ne']
  linear_combination
    Real.pi * ε ^ 2 * (ePar ⬝ᵥ (kPerpVec ePar p ⨯₃ kPerpVec ePar q)) ^ 2 *
      (sp.toReal * kPerp ePar p - sq.toReal * kPerp ePar q) ^ 2 *
      (s.toReal * kPerp ePar k + sp.toReal * kPerp ePar p + sq.toReal * kPerp ePar q) ^ 2 *
      (sωk * e p sp * e q sq - spωp * e k s * e q sq - sqωq * e k s * e p sp) * hω'

end Papers.arxiv_2310_14640
