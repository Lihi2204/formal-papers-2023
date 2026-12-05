module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Börgers, Bruce Boghosian, Natasa
   Dragovic, Anna Haensch, "A blue sky bifurcation in the dynamics of political candidates",
   arXiv:2302.07993 (v2), https://arxiv.org/abs/2302.07993. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07993.Densities
public import Papers.arxiv_2302_07993.OneCandidateDynamics

import Papers.arxiv_2302_07993.AbstentionCalculus
import Papers.arxiv_2302_07993.BifurcationJump
import Papers.arxiv_2302_07993.LowLoyaltyAsymptotics
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bimodal Discontinuity and Unimodal Interior Trapping in 1D Candidate Dynamics

This module formalizes the concrete bimodal vs. unimodal behavior of the fixed-right-candidate
ODE $\ell'(t) = \alpha\,\partial S_L / \partial \ell(\ell, 1)$ starting at $\ell(0) = -1$ from
Section 5.2 (`\label{eq:one_ODE}`, `\label{fig:DISCONTINUITY}`) of `arXiv:2302.07993v2`
(`BBDH.tex`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **High-loyalty coalescence for the bimodal electorate (`bimodal_stoppedLimit1D_eq_one_of_ge`)**:
   for every $\alpha > 0$ and $\gamma \ge 200$, $\partial S_L / \partial \ell(\ell, 1) > 0$ across
   all $\ell \in [-1, 1]$, forcing the stopped limit $\ell_\infty = 1$.
2. **Low-loyalty left-peak trapping for the bimodal electorate
   (`bimodal_eventually_stoppedLimit1D_mem_Icc`)**: since $f'(-1) > 0$ and $f'(-1/2) < 0$ for
   `bimodalPDF`, for every $\alpha > 0$ and all sufficiently small $\gamma > 0$, the trajectory
   starting at $-1$ remains trapped in $[-1, -1/2]$ and converges to an interior equilibrium
   $\ell_\infty \in [-1, -1/2]$ with $\partial S_L / \partial \ell(\ell_\infty, 1) = 0$.
3. **Equilibrium-free barrier at $\ell = 1/2$ and discontinuity of $\ell_\infty(\gamma)$
   (`bimodal_partialVoteShareLeft_pos_at_half`, `bimodal_not_continuousOn_stoppedLimit1D`)**: for
   every $\gamma > 0$, $\partial S_L / \partial \ell(1/2, 1) > 0$, so $1/2 \in (-1/2, 1)$ is never
   an equilibrium; combined with low-loyalty trapping in $[-1, -1/2]$ and high-loyalty coalescence
   at $1$, $\gamma \mapsto \ell_\infty(\gamma)$ is discontinuous on $(0, \infty)$.
4. **Unimodal contrast (`unimodal_eventually_stoppedLimit1D_mem_Icc`)**: for the unimodal
   standard normal density, $f'(-1) > 0$ and $f'(1/2) < 0$, so for sufficiently small $\gamma > 0$
   the trajectory starting at $-1$ converges to an interior equilibrium in $[-1, 1/2]$.

## Main declarations

- `Papers.«arxiv-2302.07993».bimodal_partialVoteShareLeft_pos_of_ge`
- `Papers.«arxiv-2302.07993».bimodal_stoppedLimit1D_eq_one_of_ge`
- `Papers.«arxiv-2302.07993».bimodal_eventually_stoppedLimit1D_mem_Icc`
- `Papers.«arxiv-2302.07993».bimodal_partialVoteShareLeft_pos_at_half`
- `Papers.«arxiv-2302.07993».bimodal_not_continuousOn_stoppedLimit1D`
- `Papers.«arxiv-2302.07993».unimodal_eventually_stoppedLimit1D_mem_Icc`

## Source correspondence

- `BBDH.tex` (`arXiv:2302.07993v2`, submitted 2023-02-15,
  updated 2023-10-23):
  - Section 5.2 (`\label{eq:one_ODE}`, `\label{fig:DISCONTINUITY}`, left vs. right panels of
    Figures 3–6): `bimodal_partialVoteShareLeft_pos_of_ge`,
    `bimodal_stoppedLimit1D_eq_one_of_ge`, `bimodal_eventually_stoppedLimit1D_mem_Icc`,
    `bimodal_partialVoteShareLeft_pos_at_half`, `bimodal_not_continuousOn_stoppedLimit1D`,
    `unimodal_eventually_stoppedLimit1D_mem_Icc`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_07993

open Filter MeasureTheory Set Topology
open scoped NNReal Topology

private lemma sqrt_two_pi_lt_three : Real.sqrt (2 * Real.pi) < 3 := by
  have hlt : 2 * Real.pi < 3 ^ 2 := by
    have := Real.pi_lt_four
    linarith
  exact (Real.sqrt_lt' (by norm_num)).mpr hlt

private lemma exp_three_lt_thirty_two : Real.exp 3 < 32 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hinv : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have heq : Real.exp (1 / 4 : ℝ) = (Real.exp (-(1 / 4 : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    rw [heq]
    exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
  have he1 : Real.exp 1 ≤ (4 / 3 : ℝ) ^ 4 := by
    have hexp1 : Real.exp 1 = (Real.exp (1 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp1]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hinv 4
  have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he3]
  calc (Real.exp 1) ^ 3 ≤ ((4 / 3 : ℝ) ^ 4) ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos _).le he1 3
    _ < 32 := by norm_num

private lemma inv_192_lt_half_bimodal_mul_exp {γ ℓ : ℝ} (hγ : 200 ≤ γ)
    (hℓ : ℓ ∈ Icc (-1 : ℝ) 1) :
    (1 / 192 : ℝ) <
      (1 / 2 : ℝ) * bimodalPDF ((ℓ + 1) / 2) * Real.exp (-(1 - ℓ) / (2 * γ)) := by
  have hγ_pos : 0 < γ := by linarith
  have hm_ge : 0 ≤ (ℓ + 1) / 2 := by linarith [hℓ.1]
  have hm_le : (ℓ + 1) / 2 ≤ 1 := by linarith [hℓ.2]
  have hsq : ((ℓ + 1) / 2 - 1) ^ 2 ≤ 1 := by nlinarith
  have hexp_m : Real.exp (-2) ≤ Real.exp (-2 * ((ℓ + 1) / 2 - 1) ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hf_ge : Real.exp (-2) / Real.sqrt (2 * Real.pi) ≤ bimodalPDF ((ℓ + 1) / 2) := by
    rw [bimodalPDF_eq]
    refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
    linarith [Real.exp_pos (-2 * ((ℓ + 1) / 2 + 1) ^ 2)]
  have hexp_arg : -1 ≤ -(1 - ℓ) / (2 * γ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [hℓ.1, hγ]
  have hexp_b : Real.exp (-1) ≤ Real.exp (-(1 - ℓ) / (2 * γ)) := Real.exp_le_exp.mpr hexp_arg
  have hprod_ge :
      (1 / 2 : ℝ) * (Real.exp (-2) / Real.sqrt (2 * Real.pi)) * Real.exp (-1) ≤
        (1 / 2 : ℝ) * bimodalPDF ((ℓ + 1) / 2) * Real.exp (-(1 - ℓ) / (2 * γ)) := by
    have h1 : (1 / 2 : ℝ) * (Real.exp (-2) / Real.sqrt (2 * Real.pi)) ≤
        (1 / 2 : ℝ) * bimodalPDF ((ℓ + 1) / 2) :=
      mul_le_mul_of_nonneg_left hf_ge (by norm_num)
    exact mul_le_mul h1 hexp_b (Real.exp_pos (-1)).le
      (mul_nonneg (by norm_num) (bimodalPDF_nonneg _))
  have hexp3_eq : Real.exp (-2) * Real.exp (-1) = (Real.exp 3)⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]
    norm_num
  have hnum_lt : 2 * Real.sqrt (2 * Real.pi) * Real.exp 3 < 192 := by
    have hs := sqrt_two_pi_lt_three
    have he := exp_three_lt_thirty_two
    have h1 : 2 * Real.sqrt (2 * Real.pi) < 6 := by linarith
    calc 2 * Real.sqrt (2 * Real.pi) * Real.exp 3
        < 6 * Real.exp 3 := mul_lt_mul_of_pos_right h1 (Real.exp_pos 3)
      _ < 6 * 32 := by linarith
      _ = 192 := by norm_num
  have hstrict :
      (1 / 192 : ℝ) <
        (1 / 2 : ℝ) * (Real.exp (-2) / Real.sqrt (2 * Real.pi)) * Real.exp (-1) := by
    have hrew :
        (1 / 2 : ℝ) * (Real.exp (-2) / Real.sqrt (2 * Real.pi)) * Real.exp (-1) =
          (2 * Real.sqrt (2 * Real.pi) * Real.exp 3)⁻¹ := by
      calc (1 / 2 : ℝ) * (Real.exp (-2) / Real.sqrt (2 * Real.pi)) * Real.exp (-1)
          = (1 / 2 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-2) * Real.exp (-1)) := by
              rw [div_eq_mul_inv]; ring
        _ = (1 / 2 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp 3)⁻¹ := by rw [hexp3_eq]
        _ = (2 * Real.sqrt (2 * Real.pi) * Real.exp 3)⁻¹ := by
              rw [one_div, ← mul_inv, ← mul_inv]
    rw [hrew, one_div]
    exact inv_strictAnti₀ (by positivity) hnum_lt
  exact hstrict.trans_le hprod_ge

/-- For the bimodal voter density with exponential loyalty kernel, $\partial S_L / \partial \ell
(\ell, 1) > 0$ for every $\ell \in [-1, 1]$ whenever $\gamma \ge 200$. -/
theorem bimodal_partialVoteShareLeft_pos_of_ge {γ ℓ : ℝ} (hγ : 200 ≤ γ)
    (hℓ : ℓ ∈ Icc (-1 : ℝ) 1) :
    0 < partialVoteShareLeft bimodalPDF expKernel γ ℓ 1 := by
  have hγ_pos : 0 < γ := by linarith
  have hℓ_le : ℓ ≤ 1 := hℓ.2
  have hibp := partialVoteShareLeft_exp_eq_ibp bimodalVoterDensity.toPositiveC1Density hγ_pos hℓ_le
  simp only [bimodalVoterDensity_pdf] at hibp
  have hseg_nonneg :
      0 ≤ ∫ x in Icc ℓ ((ℓ + 1) / 2), bimodalPDF x * Real.exp (-(x - ℓ) / γ) :=
    setIntegral_nonneg measurableSet_Icc fun x _ ↦
      mul_nonneg (bimodalPDF_nonneg x) (Real.exp_pos _).le
  have hiic_le :
      ∫ x in Iic ℓ, bimodalPDF x * Real.exp ((x - ℓ) / γ) ≤ 1 := by
    have hpt : ∀ x ∈ Iic ℓ, bimodalPDF x * Real.exp ((x - ℓ) / γ) ≤ bimodalPDF x := by
      intro x hx
      have harg : (x - ℓ) / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hγ_pos.le
      exact mul_le_of_le_one_right (bimodalPDF_nonneg x) (Real.exp_le_one_iff.mpr harg)
    have hint_lhs :
        IntegrableOn (fun x ↦ bimodalPDF x * Real.exp ((x - ℓ) / γ)) (Iic ℓ) volume := by
      refine integrable_bimodalPDF.integrableOn.mono'
        ((continuous_bimodalPDF.mul
          (Real.continuous_exp.comp
            ((continuous_id.sub continuous_const).div_const γ))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (bimodalPDF_nonneg x) (Real.exp_pos _).le)]
      exact hpt x hx
    have hle1 : ∫ x in Iic ℓ, bimodalPDF x * Real.exp ((x - ℓ) / γ) ≤
        ∫ x in Iic ℓ, bimodalPDF x :=
      setIntegral_mono_on hint_lhs integrable_bimodalPDF.integrableOn measurableSet_Iic hpt
    have hle2 : ∫ x in Iic ℓ, bimodalPDF x ≤ ∫ x, bimodalPDF x :=
      setIntegral_le_integral integrable_bimodalPDF (Eventually.of_forall bimodalPDF_nonneg)
    linarith [integral_bimodalPDF]
  have hinv_le :
      γ⁻¹ * ∫ x in Iic ℓ, bimodalPDF x * Real.exp ((x - ℓ) / γ) ≤ 1 / 200 := by
    have hinv_le_200 : γ⁻¹ ≤ (200 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hγ
    have hnn : 0 ≤ ∫ x in Iic ℓ, bimodalPDF x * Real.exp ((x - ℓ) / γ) :=
      setIntegral_nonneg measurableSet_Iic fun x _ ↦
        mul_nonneg (bimodalPDF_nonneg x) (Real.exp_pos _).le
    calc γ⁻¹ * ∫ x in Iic ℓ, bimodalPDF x * Real.exp ((x - ℓ) / γ)
        ≤ (200 : ℝ)⁻¹ * 1 := mul_le_mul hinv_le_200 hiic_le hnn (by norm_num)
      _ = 1 / 200 := by norm_num
  have hbdry := inv_192_lt_half_bimodal_mul_exp hγ hℓ
  rw [expKernel_def]
  rw [hibp]
  have hinv_pos : 0 < γ⁻¹ := inv_pos.mpr hγ_pos
  have hdiff_ge :
      γ⁻¹ * ((∫ x in Icc ℓ ((ℓ + 1) / 2), bimodalPDF x * Real.exp (-(x - ℓ) / γ)) -
        ∫ x in Iic ℓ, bimodalPDF x * Real.exp ((x - ℓ) / γ)) ≥ -(1 / 200) := by
    nlinarith
  linarith

/-- **High-loyalty coalescence for the bimodal electorate**: for every $\alpha > 0$ and
$\gamma \ge 200$, $L$'s stopped limit starting from $\ell(0) = -1$ with $r = 1$ fixed equals $1$. -/
theorem bimodal_stoppedLimit1D_eq_one_of_ge {α γ : ℝ} (hα : 0 < α) (hγ : 200 ≤ γ) :
    stoppedLimit1D bimodalVoterDensity.toPositiveC1Density α γ 1 (-1) = 1 :=
  stoppedLimit1D_eq_right_of_forall_pos bimodalVoterDensity.toPositiveC1Density hα
    (by linarith) (by norm_num : (-1 : ℝ) < 1)
    (fun _ hℓ ↦ by
      simp only [bimodalVoterDensity_pdf]
      exact bimodal_partialVoteShareLeft_pos_of_ge hγ hℓ)

private lemma deriv_bimodalPDF_neg_one_pos : 0 < deriv bimodalPDF (-1) := by
  rw [deriv_bimodalPDF_eq]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  refine div_pos ?_ hsqrt_pos
  have hexp_pos : 0 < Real.exp (-8) := Real.exp_pos (-8)
  have hnum :
      -4 * (-1 - 1 : ℝ) * Real.exp (-2 * (-1 - 1) ^ 2) -
        4 * (-1 + 1 : ℝ) * Real.exp (-2 * (-1 + 1) ^ 2) = 8 * Real.exp (-8) := by
    norm_num
  linarith

private lemma deriv_bimodalPDF_neg_half_neg : deriv bimodalPDF (-(1 / 2 : ℝ)) < 0 := by
  rw [deriv_bimodalPDF_eq]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  refine div_neg_of_neg_of_pos ?_ hsqrt_pos
  have hnum :
      -4 * (-(1 / 2 : ℝ) - 1) * Real.exp (-2 * (-(1 / 2 : ℝ) - 1) ^ 2) -
        4 * (-(1 / 2 : ℝ) + 1) * Real.exp (-2 * (-(1 / 2 : ℝ) + 1) ^ 2) =
        6 * Real.exp (-(9 / 2 : ℝ)) - 2 * Real.exp (-(1 / 2 : ℝ)) := by
    norm_num
  rw [hnum]
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he4 : (16 : ℝ) ≤ Real.exp 4 := by
    have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
    have hexp4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  have hrel : 16 * Real.exp (-(9 / 2 : ℝ)) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    calc 16 * Real.exp (-(9 / 2 : ℝ))
        ≤ Real.exp 4 * Real.exp (-(9 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right he4 (Real.exp_pos _).le
      _ = Real.exp (-(1 / 2 : ℝ)) := by
          rw [← Real.exp_add]
          norm_num
  linarith [Real.exp_pos (-(9 / 2 : ℝ))]

/-- **Low-loyalty left-peak trapping for the bimodal electorate**: for every $\alpha > 0$ and all
sufficiently small $\gamma > 0$, the trajectory starting at $\ell(0) = -1$ with $r = 1$ fixed
stays inside $[-1, -1/2]$ and converges to an interior equilibrium $\ell_\infty \in [-1, -1/2]$. -/
theorem bimodal_eventually_stoppedLimit1D_mem_Icc {α : ℝ} (hα : 0 < α) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      stoppedLimit1D bimodalVoterDensity.toPositiveC1Density α γ 1 (-1) ∈
          Icc (-1 : ℝ) (-(1 / 2 : ℝ)) ∧
        partialVoteShareLeft bimodalPDF expKernel γ
          (stoppedLimit1D bimodalVoterDensity.toPositiveC1Density α γ 1 (-1)) 1 = 0 := by
  have hpos_neg1 := eventually_partialVoteShareLeft_pos_of_deriv_pos
    bimodalVoterDensity.toPositiveC1Density expLoyaltyKernel (by norm_num : (-1 : ℝ) < 1)
    (by simpa [bimodalVoterDensity_pdf] using deriv_bimodalPDF_neg_one_pos)
  have hneg_half := eventually_partialVoteShareLeft_neg_of_deriv_neg
    bimodalVoterDensity.toPositiveC1Density expLoyaltyKernel
    (by norm_num : -(1 / 2 : ℝ) < 1)
    (by simpa [bimodalVoterDensity_pdf] using deriv_bimodalPDF_neg_half_neg)
  filter_upwards [self_mem_nhdsWithin, hpos_neg1, hneg_half] with γ (hγ : 0 < γ) hp hn
  simp only [bimodalVoterDensity_pdf, expLoyaltyKernel_kernel] at hp hn
  obtain ⟨_, _, _, hmem, heq⟩ := oneCandidate_mem_Icc_of_nonneg_nonpos
    bimodalVoterDensity.toPositiveC1Density hα hγ le_rfl
    (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)) (by norm_num : -(1 / 2 : ℝ) < 1)
    (by simpa [bimodalVoterDensity_pdf] using hp.le)
    (by simpa [bimodalVoterDensity_pdf] using hn.le)
  simp only [bimodalVoterDensity_pdf] at heq
  exact ⟨hmem, heq⟩

private lemma integrableOn_exp_sub_div_Iic {γ : ℝ} (hγ : 0 < γ) (B : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp ((x - B) / γ)) (Iic B) volume := by
  have hIci : IntegrableOn (fun z : ℝ ↦ Real.exp (-z / γ)) (Ici (0 : ℝ)) volume := by
    refine LoyaltyKernel.integrableOn_Ici_of_isBigO _
      (Real.continuous_exp.comp (continuous_id.neg.div_const γ)).continuousOn
      (Asymptotics.isBigO_iff.mpr ⟨2 * γ ^ 2, eventually_atTop.mpr ⟨γ, fun z hz ↦ ?_⟩⟩)
    have hz_pos : 0 < z := lt_of_lt_of_le hγ hz
    have hsq : (z / γ) ^ 2 / 2 ≤ Real.exp (z / γ) := by
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (z / γ) (by positivity) 2
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le _),
      neg_div, Real.exp_neg, Real.rpow_neg hz_pos.le,
      show z ^ (2 : ℝ) = z ^ (2 : ℕ) by norm_cast]
    exact (inv_anti₀ (by positivity) hsq).trans_eq (by field_simp [hγ.ne', hz_pos.ne'])
  have hIic0 : IntegrableOn (fun x : ℝ ↦ Real.exp (x / γ)) (Iic (0 : ℝ)) volume := by
    have hneg := hIci.comp_neg
    rw [Set.neg_Ici, neg_zero] at hneg
    refine IntegrableOn.congr_fun hneg (fun x _ ↦ ?_) measurableSet_Iic
    rw [neg_neg]
  have h0 : IntegrableOn (fun x : ℝ ↦ Real.exp ((x - B) / γ)) (Iic (0 : ℝ)) volume := by
    refine IntegrableOn.congr_fun (hIic0.const_mul (Real.exp (-B / γ)))
      (fun x _ ↦ ?_) measurableSet_Iic
    rw [← Real.exp_add]
    congr 1
    ring
  have hcpt : IntegrableOn (fun x : ℝ ↦ Real.exp ((x - B) / γ)) (Icc 0 (max B 0)) volume :=
    (Real.continuous_exp.comp
      ((continuous_id.sub continuous_const).div_const γ)).continuousOn.integrableOn_compact
      isCompact_Icc
  refine (h0.union hcpt).mono_set fun x (hx : x ≤ B) ↦ ?_
  by_cases hx0 : x ≤ 0
  · exact Or.inl hx0
  · exact Or.inr ⟨by linarith, le_max_of_le_left hx⟩

private lemma integral_Iic_exp_sub_div {γ : ℝ} (hγ : 0 < γ) (B : ℝ) :
    ∫ x in Iic B, Real.exp ((x - B) / γ) = γ := by
  have hint_exp := integrableOn_exp_sub_div_Iic hγ B
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ γ * Real.exp ((t - B) / γ)) (Real.exp ((x - B) / γ)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - B) / γ) (1 / γ) x :=
      ((hasDerivAt_id' x).sub_const B).div_const γ
    convert (h1.exp).const_mul γ using 1
    field_simp [hγ.ne']
  have htend : Tendsto (fun t : ℝ ↦ γ * Real.exp ((t - B) / γ)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t / γ) atBot atBot := tendsto_id.atBot_div_const hγ
    have h2 :
        Tendsto (fun t : ℝ ↦ (γ * Real.exp (-B / γ)) * Real.exp (t / γ)) atBot (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (Real.tendsto_exp_atBot.comp h1).const_mul _
    refine h2.congr fun t ↦ ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hres := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun x _ ↦ hderiv x) hint_exp htend (a := B)
  simpa [sub_self, Real.exp_zero] using hres

private lemma bimodal_partialVoteShareLeft_pos_at_neg_barrier {γ : ℝ} (hγ : 0 < γ) :
    0 < partialVoteShareLeft bimodalPDF expKernel γ (-(4 + 1 / γ)) 1 := by
  let B : ℝ := -(4 + 1 / γ)
  have hB_lt_neg4 : B < -4 := by
    have : 0 < 1 / γ := one_div_pos.mpr hγ
    dsimp only [B]; linarith
  have hB_le_one : B ≤ 1 := by linarith
  have hibp := partialVoteShareLeft_exp_eq_ibp bimodalVoterDensity.toPositiveC1Density hγ hB_le_one
  simp only [bimodalVoterDensity_pdf] at hibp
  have hseg_nonneg :
      0 ≤ ∫ x in Icc B ((B + 1) / 2), bimodalPDF x * Real.exp (-(x - B) / γ) :=
    setIntegral_nonneg measurableSet_Icc fun x _ ↦
      mul_nonneg (bimodalPDF_nonneg x) (Real.exp_pos _).le
  have hmono_B : ∀ x ≤ B, bimodalPDF x ≤ bimodalPDF B := by
    intro x hx
    rw [bimodalPDF_eq, bimodalPDF_eq]
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
    have h1 : Real.exp (-2 * (x - 1) ^ 2) ≤ Real.exp (-2 * (B - 1) ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-2 * (x + 1) ^ 2) ≤ Real.exp (-2 * (B + 1) ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hiic_le :
      γ⁻¹ * ∫ x in Iic B, bimodalPDF x * Real.exp ((x - B) / γ) ≤ bimodalPDF B := by
    have hint_exp := integrableOn_exp_sub_div_Iic hγ B
    have hint_lhs :
        IntegrableOn (fun x ↦ bimodalPDF x * Real.exp ((x - B) / γ)) (Iic B) volume := by
      refine (hint_exp.const_mul (bimodalPDF B)).mono'
        ((continuous_bimodalPDF.mul
          (Real.continuous_exp.comp
            ((continuous_id.sub continuous_const).div_const γ))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (bimodalPDF_nonneg x) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (hmono_B x hx) (Real.exp_pos _).le
    have hmono_int : ∫ x in Iic B, bimodalPDF x * Real.exp ((x - B) / γ) ≤
        ∫ x in Iic B, bimodalPDF B * Real.exp ((x - B) / γ) :=
      setIntegral_mono_on hint_lhs (hint_exp.const_mul _) measurableSet_Iic fun x hx ↦
        mul_le_mul_of_nonneg_right (hmono_B x hx) (Real.exp_pos _).le
    rw [integral_const_mul, integral_Iic_exp_sub_div hγ B] at hmono_int
    calc γ⁻¹ * ∫ x in Iic B, bimodalPDF x * Real.exp ((x - B) / γ)
        ≤ γ⁻¹ * (bimodalPDF B * γ) :=
          mul_le_mul_of_nonneg_left hmono_int (inv_nonneg.mpr hγ.le)
      _ = bimodalPDF B := by field_simp [hγ.ne']
  have hbdry_gt :
      bimodalPDF B < (1 / 2 : ℝ) * bimodalPDF ((B + 1) / 2) * Real.exp (-(1 - B) / (2 * γ)) := by
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hB_lhs : bimodalPDF B ≤ 2 * Real.exp (-2 * (B + 1) ^ 2) / Real.sqrt (2 * Real.pi) := by
      rw [bimodalPDF_eq]
      refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
      have hexp_le : Real.exp (-2 * (B - 1) ^ 2) ≤ Real.exp (-2 * (B + 1) ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
    have hB_rhs :
        (1 / 2 : ℝ) * (Real.exp (-2 * ((B + 1) / 2 + 1) ^ 2) / Real.sqrt (2 * Real.pi)) *
          Real.exp (-(1 - B) / (2 * γ)) ≤
        (1 / 2 : ℝ) * bimodalPDF ((B + 1) / 2) * Real.exp (-(1 - B) / (2 * γ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [bimodalPDF_eq]
      refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
      linarith [Real.exp_pos (-2 * ((B + 1) / 2 - 1) ^ 2)]
    let u : ℝ := -B
    have hu : 4 + 1 / γ = u := by dsimp only [u, B]; ring
    have hu_gt4 : 4 < u := by linarith
    have hinv_le : 1 / γ ≤ u - 4 := by linarith
    have hlin_bound : (1 - B) / (2 * γ) ≤ u ^ 2 - 4 * u := by
      have h1 : (1 - B) / (2 * γ) = ((1 + u) / 2) * (1 / γ) := by
        dsimp only [u]; field_simp [hγ.ne']; ring
      have h2 : (1 + u) / 2 ≤ u := by linarith
      rw [h1]
      nlinarith [one_div_pos.mpr hγ]
    have hexp_gap :
        -2 * (B + 1) ^ 2 + 2 ≤ -2 * ((B + 1) / 2 + 1) ^ 2 + -(1 - B) / (2 * γ) := by
      have hB1 : -2 * (B + 1) ^ 2 = -2 * u ^ 2 + 4 * u - 2 := by dsimp only [u]; ring
      have hB2 : -2 * ((B + 1) / 2 + 1) ^ 2 = -(1 / 2 : ℝ) * u ^ 2 + 3 * u - 9 / 2 := by
        dsimp only [u]; ring
      have hdiv_neg : -(1 - B) / (2 * γ) = -((1 - B) / (2 * γ)) := by ring
      rw [hB1, hB2, hdiv_neg]
      nlinarith
    have he2 : (4 : ℝ) < Real.exp 2 := by
      have he1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hexp2]
      nlinarith
    have hmain :
        2 * Real.exp (-2 * (B + 1) ^ 2) <
          (1 / 2 : ℝ) * Real.exp (-2 * ((B + 1) / 2 + 1) ^ 2) * Real.exp (-(1 - B) / (2 * γ)) := by
      have h1 : Real.exp (-2 * (B + 1) ^ 2 + 2) ≤
          Real.exp (-2 * ((B + 1) / 2 + 1) ^ 2) * Real.exp (-(1 - B) / (2 * γ)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr hexp_gap
      rw [Real.exp_add] at h1
      have hpos_e : 0 < Real.exp (-2 * (B + 1) ^ 2) := Real.exp_pos _
      nlinarith
    have hdiv :
        2 * Real.exp (-2 * (B + 1) ^ 2) / Real.sqrt (2 * Real.pi) <
          (1 / 2 : ℝ) * (Real.exp (-2 * ((B + 1) / 2 + 1) ^ 2) / Real.sqrt (2 * Real.pi)) *
            Real.exp (-(1 - B) / (2 * γ)) := by
      have hrew :
          (1 / 2 : ℝ) * (Real.exp (-2 * ((B + 1) / 2 + 1) ^ 2) / Real.sqrt (2 * Real.pi)) *
            Real.exp (-(1 - B) / (2 * γ)) =
          ((1 / 2 : ℝ) * Real.exp (-2 * ((B + 1) / 2 + 1) ^ 2) * Real.exp (-(1 - B) / (2 * γ))) /
            Real.sqrt (2 * Real.pi) := by ring
      rw [hrew]
      exact div_lt_div_of_pos_right hmain hsqrt_pos
    exact hB_lhs.trans_lt (hdiv.trans_le hB_rhs)
  rw [expKernel_def, hibp]
  have hinv_pos : 0 < γ⁻¹ := inv_pos.mpr hγ
  nlinarith

private lemma taylor_exp_four {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  linarith

private lemma two_mul_le_exp_sub_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    2 * u ≤ Real.exp u - Real.exp (-u) := by
  have hpos : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    linarith
  have hqm_pos : 0 < 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
  have hprod : 1 ≤ (1 - u + u ^ 2 / 2) * Real.exp u := by
    calc (1 : ℝ) ≤ 1 + u ^ 4 / 4 := by linarith [show 0 ≤ u ^ 4 / 4 by positivity]
      _ = (1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2) := by ring
      _ ≤ (1 - u + u ^ 2 / 2) * Real.exp u := mul_le_mul_of_nonneg_left hpos hqm_pos.le
  have hneg : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-u)).le
    rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul
  linarith

private lemma sqrt_two_pi_le_251_div_100 : Real.sqrt (2 * Real.pi) ≤ 251 / 100 := by
  have hlt : 2 * Real.pi < (251 / 100 : ℝ) ^ 2 := by
    have := Real.pi_lt_d2
    linarith
  exact ((Real.sqrt_lt' (by norm_num)).mpr hlt).le

private lemma half_exp_neg_eighth_ge :
    (11 / 25 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 8 : ℝ)) := by
  have h1 : (31 / 32 : ℝ) ≤ Real.exp (-(1 / 32 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 32 : ℝ))]
  have h4 : ((31 / 32 : ℝ) ^ 4) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    have heq : Real.exp (-(1 / 8 : ℝ)) = (Real.exp (-(1 / 32 : ℝ))) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    exact pow_le_pow_left₀ (by norm_num) h1 4
  linarith [show (11 / 25 : ℝ) ≤ (1 / 2 : ℝ) * (31 / 32 : ℝ) ^ 4 by norm_num]

private lemma four_exp_neg_five_eighths_ge :
    (21 / 10 : ℝ) ≤ 4 * Real.exp (-(5 / 8 : ℝ)) := by
  have h1 : (31 / 32 : ℝ) ≤ Real.exp (-(1 / 32 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 32 : ℝ))]
  have h20 : ((31 / 32 : ℝ) ^ 20) ≤ Real.exp (-(5 / 8 : ℝ)) := by
    have heq : Real.exp (-(5 / 8 : ℝ)) = (Real.exp (-(1 / 32 : ℝ))) ^ 20 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    exact pow_le_pow_left₀ (by norm_num) h1 20
  linarith [show (21 / 10 : ℝ) ≤ 4 * (31 / 32 : ℝ) ^ 20 by norm_num]

private lemma exp_neg_nine_eighths_le : Real.exp (-(9 / 8 : ℝ)) ≤ 33 / 100 := by
  have h1 : 1 + (9 / 32 : ℝ) + (9 / 32 : ℝ) ^ 2 / 2 ≤ Real.exp (9 / 32 : ℝ) := by
    have h := taylor_exp_four (by norm_num : (0 : ℝ) ≤ 9 / 32)
    linarith
  have h4 : (1 + (9 / 32 : ℝ) + (9 / 32 : ℝ) ^ 2 / 2) ^ 4 ≤ Real.exp (9 / 8 : ℝ) := by
    have heq : Real.exp (9 / 8 : ℝ) = (Real.exp (9 / 32 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    exact pow_le_pow_left₀ (by norm_num) h1 4
  rw [Real.exp_neg]
  exact (inv_anti₀ (by norm_num) h4).trans (by norm_num)

private lemma bimodalPDF_three_quarters_le :
    bimodalPDF (3 / 4) ≤ 1 / Real.sqrt (2 * Real.pi) := by
  rw [bimodalPDF_eq]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have h1 : Real.exp (-2 * (3 / 4 - 1 : ℝ) ^ 2) ≤ 8 / 9 := by
    rw [show -2 * (3 / 4 - 1 : ℝ) ^ 2 = -(1 / 8 : ℝ) by norm_num, Real.exp_neg]
    have ha : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
    exact (inv_anti₀ (by norm_num) ha).trans_eq (by norm_num)
  have h2 : Real.exp (-2 * (3 / 4 + 1 : ℝ) ^ 2) ≤ 1 / 9 := by
    rw [show -2 * (3 / 4 + 1 : ℝ) ^ 2 = -(49 / 8 : ℝ) by norm_num, Real.exp_neg]
    have hb : (9 : ℝ) ≤ Real.exp (49 / 8 : ℝ) := by
      have ht := taylor_exp_four (by norm_num : (0 : ℝ) ≤ 49 / 8)
      linarith
    exact (inv_anti₀ (by norm_num) hb).trans_eq (by norm_num)
  linarith

private lemma deriv_bimodalPDF_nonneg_on_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (3 / 4)) :
    0 ≤ deriv bimodalPDF x := by
  rw [deriv_bimodalPDF_eq]
  refine div_nonneg ?_ (Real.sqrt_nonneg _)
  have hexp_eq : Real.exp (-2 * (x - 1) ^ 2) =
      Real.exp (8 * x) * Real.exp (-2 * (x + 1) ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : 1 + 8 * x ≤ Real.exp (8 * x) := by linarith [Real.add_one_le_exp (8 * x)]
  have h2 : 1 + x ≤ (1 - x) * (1 + 8 * x) := by nlinarith [hx.1, hx.2]
  have h3 : 1 + x ≤ (1 - x) * Real.exp (8 * x) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith [hx.2]))
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-2 * (x + 1) ^ 2)).le
  rw [hexp_eq]
  linarith

private lemma deriv_bimodalPDF_ge_on_Icc {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    (27 / 50 : ℝ) / Real.sqrt (2 * Real.pi) ≤ deriv bimodalPDF x := by
  rw [deriv_bimodalPDF_eq]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  let v : ℝ := 1 - x
  have hv_lo : 1 / 4 ≤ v := by dsimp only [v]; linarith [hx.2]
  have hv_hi : v ≤ 3 / 4 := by dsimp only [v]; linarith [hx.1]
  have hpos_term : (4 / 5 : ℝ) ≤ 4 * (1 - x) * Real.exp (-2 * (x - 1) ^ 2) := by
    have hbase : 0 ≤ 1 - v ^ 2 / 2 := by nlinarith
    have hstep : 1 - v ^ 2 / 2 ≤ Real.exp (-v ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (-v ^ 2 / 2)]
    have hpow : (1 - v ^ 2 / 2) ^ 4 ≤ Real.exp (-2 * (x - 1) ^ 2) := by
      have heq : Real.exp (-2 * (x - 1) ^ 2) = (Real.exp (-v ^ 2 / 2)) ^ 4 := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp only [v]
        ring
      rw [heq]
      exact pow_le_pow_left₀ hbase hstep 4
    let p : ℝ := v - 1 / 4
    let q : ℝ := 3 / 4 - v
    have hp : 0 ≤ p := sub_nonneg.mpr hv_lo
    have hq : 0 ≤ q := sub_nonneg.mpr hv_hi
    have hpolya : (1 / 2 : ℝ) ^ 9 * (4 * v * (1 - v ^ 2 / 2) ^ 4 - 4 / 5) =
        (423301 / 5242880 : ℝ) * q ^ 9 +
          (10661639 / 5242880 : ℝ) * p * q ^ 8 +
          (15841429 / 1310720 : ℝ) * p ^ 2 * q ^ 7 +
          (44407571 / 1310720 : ℝ) * p ^ 3 * q ^ 6 +
          (140463403 / 2621440 : ℝ) * p ^ 4 * q ^ 5 +
          (132787073 / 2621440 : ℝ) * p ^ 5 * q ^ 4 +
          (37267201 / 1310720 : ℝ) * p ^ 6 * q ^ 3 +
          (11477359 / 1310720 : ℝ) * p ^ 7 * q ^ 2 +
          (5991629 / 5242880 : ℝ) * p ^ 8 * q +
          (3311 / 5242880 : ℝ) * p ^ 9 := by
      dsimp only [p, q]
      ring
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ 9 * (4 * v * (1 - v ^ 2 / 2) ^ 4 - 4 / 5) := by
      rw [hpolya]
      positivity
    have hpoly_le : (4 / 5 : ℝ) ≤ 4 * v * (1 - v ^ 2 / 2) ^ 4 := by linarith
    calc (4 / 5 : ℝ) ≤ 4 * v * (1 - v ^ 2 / 2) ^ 4 := hpoly_le
      _ ≤ 4 * (1 - x) * Real.exp (-2 * (x - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hpow (by dsimp only [v]; linarith)
  have hneg_term : 4 * (x + 1) * Real.exp (-2 * (x + 1) ^ 2) ≤ 6 / 25 := by
    let δ : ℝ := x - 1 / 4
    have hδ : 0 ≤ δ := sub_nonneg.mpr hx.1
    have hexp_le : Real.exp (-2 * (x + 1) ^ 2) ≤
        Real.exp (-(25 / 8 : ℝ)) * Real.exp (-5 * δ) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [δ]
      nlinarith
    have hlin : 4 * (x + 1) ≤ 5 * Real.exp (5 * δ) := by
      have h1 : 1 + 5 * δ ≤ Real.exp (5 * δ) := by linarith [Real.add_one_le_exp (5 * δ)]
      dsimp only [δ] at h1 ⊢
      linarith
    have hprod : 4 * (x + 1) * Real.exp (-2 * (x + 1) ^ 2) ≤ 5 * Real.exp (-(25 / 8 : ℝ)) := by
      calc 4 * (x + 1) * Real.exp (-2 * (x + 1) ^ 2)
          ≤ (5 * Real.exp (5 * δ)) * (Real.exp (-(25 / 8 : ℝ)) * Real.exp (-5 * δ)) :=
            mul_le_mul hlin hexp_le (Real.exp_pos _).le (by positivity)
        _ = 5 * Real.exp (-(25 / 8 : ℝ)) * (Real.exp (5 * δ) * Real.exp (-5 * δ)) := by ring
        _ = 5 * Real.exp (-(25 / 8 : ℝ)) := by
            rw [← Real.exp_add, show 5 * δ + -5 * δ = 0 by ring, Real.exp_zero, mul_one]
    have he25 : Real.exp (-(25 / 8 : ℝ)) ≤ 1 / 21 := by
      have h1 : 1 + (25 / 32 : ℝ) + (25 / 32 : ℝ) ^ 2 / 2 + (25 / 32 : ℝ) ^ 3 / 6 ≤
          Real.exp (25 / 32 : ℝ) := by
        have ht := taylor_exp_four (by norm_num : (0 : ℝ) ≤ 25 / 32)
        linarith
      have h4 : (21 : ℝ) ≤ Real.exp (25 / 8 : ℝ) := by
        have heq : Real.exp (25 / 8 : ℝ) = (Real.exp (25 / 32 : ℝ)) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [heq]
        exact (show (21 : ℝ) ≤
            (1 + (25 / 32 : ℝ) + (25 / 32 : ℝ) ^ 2 / 2 + (25 / 32 : ℝ) ^ 3 / 6) ^ 4 by
          norm_num).trans (pow_le_pow_left₀ (by norm_num) h1 4)
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num) h4).trans_eq (by norm_num)
    linarith
  linarith

private lemma bimodal_partialVoteShareLeft_pos_at_half_small {γ : ℝ} (hγ : 0 < γ)
    (hγ_le : γ ≤ 5 / 36) :
    0 < partialVoteShareLeft bimodalPDF expKernel γ (1 / 2) 1 := by
  let S : ℝ := Real.sqrt (2 * Real.pi)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hfull : Integrable (fun x ↦ deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ)) volume := by
    refine (integrable_deriv_mul_scaled_abs_left
      bimodalVoterDensity.toPositiveC1Density expLoyaltyKernel hγ (1 / 2)).congr
      (Eventually.of_forall fun x ↦ ?_)
    simp [bimodalVoterDensity_pdf, neg_div]
  have hsplit_iic :
      ∫ x in Iic (3 / 4 : ℝ), deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ) =
        (∫ x in Iic (0 : ℝ), deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ)) +
          ∫ x in (0 : ℝ)..(3 / 4 : ℝ), deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ) := by
    have h := intervalIntegral.integral_Iic_sub_Iic hfull.integrableOn hfull.integrableOn
      (a := (0 : ℝ)) (b := (3 / 4 : ℝ))
    linarith
  have hsplit_seg :
      ∫ x in (0 : ℝ)..(3 / 4 : ℝ), deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ) =
        (∫ x in (0 : ℝ)..(1 / 4 : ℝ), deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ)) +
          (∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ)) +
          ∫ x in (1 / 2 : ℝ)..(3 / 4 : ℝ), deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := (1 / 4 : ℝ))
      (c := (3 / 4 : ℝ)) hfull.intervalIntegrable hfull.intervalIntegrable
    have h2 := intervalIntegral.integral_add_adjacent_intervals (a := (1 / 4 : ℝ))
      (b := (1 / 2 : ℝ)) (c := (3 / 4 : ℝ)) hfull.intervalIntegrable hfull.intervalIntegrable
    linarith
  have hiic_ge :
      -(8 / S) * γ * Real.exp (-1 / (2 * γ)) ≤
        ∫ x in Iic (0 : ℝ), deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ) := by
    have hint_dom := (integrableOn_exp_sub_div_Iic hγ 0).const_mul
      (-(8 / S) * Real.exp (-1 / (2 * γ)))
    have hmono := setIntegral_mono_on hint_dom hfull.integrableOn measurableSet_Iic fun x hx ↦ ?_
    · rw [integral_const_mul, integral_Iic_exp_sub_div hγ 0] at hmono
      linarith
    · have hx0 : x ≤ 0 := hx
      have hexp_rw : Real.exp (-|1 / 2 - x| / γ) =
          Real.exp (-1 / (2 * γ)) * Real.exp ((x - 0) / γ) := by
        rw [abs_of_nonneg (by linarith), ← Real.exp_add]
        congr 1
        ring
      rw [hexp_rw, mul_assoc]
      exact mul_le_mul_of_nonneg_right (neg_le_of_abs_le (abs_deriv_bimodalPDF_le x))
        (by positivity)
  have hseg0_ge :
      0 ≤ ∫ x in (0 : ℝ)..(1 / 4 : ℝ), deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_nonneg measurableSet_Ioc fun x hx ↦
      mul_nonneg (deriv_bimodalPDF_nonneg_on_Icc ⟨hx.1.le, by linarith [hx.2]⟩)
        (Real.exp_pos _).le
  have hseg1_ge :
      ((27 / 50 : ℝ) / S) * γ * (1 - Real.exp (-1 / (4 * γ))) ≤
        ∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ) := by
    have hcont_rhs : Continuous (fun x : ℝ ↦ ((27 / 50 : ℝ) / S) * Real.exp ((x - 1 / 2) / γ)) :=
      continuous_const.mul
        (Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const γ))
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
      (hcont_rhs.intervalIntegrable _ _) hfull.intervalIntegrable fun x hx ↦ ?_
    · have hftc : ∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), Real.exp ((x - 1 / 2) / γ) =
          γ * (1 - Real.exp (-1 / (4 * γ))) := by
        have hd : ∀ x ∈ uIcc (1 / 4 : ℝ) (1 / 2 : ℝ),
            HasDerivAt (fun t : ℝ ↦ γ * Real.exp ((t - 1 / 2) / γ))
              (Real.exp ((x - 1 / 2) / γ)) x := by
          intro x _
          convert ((((hasDerivAt_id' x).sub_const (1 / 2)).div_const γ).exp).const_mul γ using 1
          field_simp [hγ.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_exp.comp
            ((continuous_id.sub continuous_const).div_const γ)).intervalIntegrable _ _)]
        rw [show (1 / 2 - 1 / 2 : ℝ) / γ = 0 by ring, Real.exp_zero,
          show (1 / 4 - 1 / 2 : ℝ) / γ = -1 / (4 * γ) by ring]
        ring
      rw [intervalIntegral.integral_const_mul, hftc] at hmono
      linarith
    · have hexp_eq : Real.exp (-|1 / 2 - x| / γ) = Real.exp ((x - 1 / 2) / γ) := by
        rw [abs_of_nonneg (by linarith [hx.2])]
        congr 1
        ring
      rw [hexp_eq]
      exact mul_le_mul_of_nonneg_right
        (deriv_bimodalPDF_ge_on_Icc ⟨hx.1, by linarith [hx.2]⟩) (Real.exp_pos _).le
  have hseg2_ge :
      ((27 / 50 : ℝ) / S) * γ * (1 - Real.exp (-1 / (4 * γ))) ≤
        ∫ x in (1 / 2 : ℝ)..(3 / 4 : ℝ), deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ) := by
    have hcont_rhs : Continuous (fun x : ℝ ↦ ((27 / 50 : ℝ) / S) * Real.exp (-(x - 1 / 2) / γ)) :=
      continuous_const.mul
        (Real.continuous_exp.comp (((continuous_id.sub continuous_const).neg).div_const γ))
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
      (hcont_rhs.intervalIntegrable _ _) hfull.intervalIntegrable fun x hx ↦ ?_
    · have hftc : ∫ x in (1 / 2 : ℝ)..(3 / 4 : ℝ), Real.exp (-(x - 1 / 2) / γ) =
          γ * (1 - Real.exp (-1 / (4 * γ))) := by
        have hd : ∀ x ∈ uIcc (1 / 2 : ℝ) (3 / 4 : ℝ),
            HasDerivAt (fun t : ℝ ↦ -γ * Real.exp (-(t - 1 / 2) / γ))
              (Real.exp (-(x - 1 / 2) / γ)) x := by
          intro x _
          have h1 : HasDerivAt (fun t : ℝ ↦ -(t - 1 / 2) / γ) (-1 / γ) x :=
            (((hasDerivAt_id' x).sub_const (1 / 2)).neg).div_const γ
          convert (h1.exp).const_mul (-γ) using 1
          field_simp [hγ.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_exp.comp
            (((continuous_id.sub continuous_const).neg).div_const γ)).intervalIntegrable _ _)]
        rw [show -(1 / 2 - 1 / 2 : ℝ) / γ = 0 by ring, Real.exp_zero,
          show -(3 / 4 - 1 / 2 : ℝ) / γ = -1 / (4 * γ) by ring]
        ring
      rw [intervalIntegral.integral_const_mul, hftc] at hmono
      linarith
    · have hexp_eq : Real.exp (-|1 / 2 - x| / γ) = Real.exp (-(x - 1 / 2) / γ) := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.1])]
      rw [hexp_eq]
      exact mul_le_mul_of_nonneg_right
        (deriv_bimodalPDF_ge_on_Icc ⟨by linarith [hx.1], hx.2⟩) (Real.exp_pos _).le
  let s : ℝ := 1 / (4 * γ)
  have hs_ge : 9 / 5 ≤ s := by
    dsimp only [s]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hs_pos : 0 < s := by linarith
  let E : ℝ := 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24
  have hE_pos : 0 < E := by dsimp only [E]; positivity
  let u : ℝ := Real.exp (-s)
  have hu_le : u ≤ 1 / E := by
    dsimp only [u]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hE_pos (taylor_exp_four hs_pos.le)
  have hu_pos : 0 < u := Real.exp_pos _
  have hbdry_le :
      (1 / 2 : ℝ) * bimodalPDF (3 / 4) * Real.exp (-(|1 - (1 / 2 : ℝ)| / (2 * γ))) ≤
        (1 / 2 : ℝ) * (1 / S) * u := by
    have heq : -(|1 - (1 / 2 : ℝ)| / (2 * γ)) = -s := by
      dsimp only [s]
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, abs_of_pos (by norm_num)]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left bimodalPDF_three_quarters_le (by norm_num)) hu_pos.le
  have h_raw :
      (-(1 / 2 : ℝ) * u + (27 / (100 * s)) * (1 - u) - (2 / s) * u ^ 2) / S ≤
        partialVoteShareLeft bimodalPDF expKernel γ (1 / 2) 1 := by
    rw [partialVoteShareLeft_apply]
    simp only [expKernel_apply]
    rw [show ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 by norm_num]
    have hneg_div : (fun x ↦ deriv bimodalPDF x * Real.exp (-(|1 / 2 - x| / γ))) =
        fun x ↦ deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ) := by
      ext x; rw [neg_div]
    rw [hneg_div, hsplit_iic, hsplit_seg]
    have hs_γ : γ = 1 / (4 * s) := by dsimp only [s]; field_simp [hγ.ne']
    have hu_1 : Real.exp (-1 / (4 * γ)) = u := by
      dsimp only [u, s]; congr 1; ring
    have hu_2 : Real.exp (-1 / (2 * γ)) = u ^ 2 := by
      dsimp only [u, s]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hu_1] at hseg1_ge hseg2_ge
    rw [hu_2] at hiic_ge
    have hsum_int :
        ((27 / (100 * s)) * (1 - u) - (2 / s) * u ^ 2) / S ≤
          (∫ x in Iic (0 : ℝ), deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ)) +
            ((∫ x in (0 : ℝ)..(1 / 4 : ℝ), deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ)) +
              (∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ),
                deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ)) +
              ∫ x in (1 / 2 : ℝ)..(3 / 4 : ℝ),
                deriv bimodalPDF x * Real.exp (-|1 / 2 - x| / γ)) := by
      have halg :
          ((27 / (100 * s)) * (1 - u) - (2 / s) * u ^ 2) / S =
            -(8 / S) * γ * u ^ 2 +
              (((27 / 50 : ℝ) / S) * γ * (1 - u) + ((27 / 50 : ℝ) / S) * γ * (1 - u)) := by
        rw [hs_γ]
        field_simp [hS_pos.ne', hs_pos.ne']
        ring
      linarith
    have hbdry' : -(1 / 2 : ℝ) * (1 / S) * u ≤
        -(1 / 2 : ℝ) * bimodalPDF (3 / 4) * Real.exp (-(|1 - (1 / 2 : ℝ)| / (2 * γ))) := by
      linarith
    calc (-(1 / 2 : ℝ) * u + (27 / (100 * s)) * (1 - u) - (2 / s) * u ^ 2) / S
        = -(1 / 2 : ℝ) * (1 / S) * u +
            ((27 / (100 * s)) * (1 - u) - (2 / s) * u ^ 2) / S := by ring
      _ ≤ _ := add_le_add hbdry' hsum_int
  have hmono_u :
      (-50 * s * E + 27 * (E - 1) * E - 200) / (100 * s * E ^ 2) ≤
        -(1 / 2 : ℝ) * u + (27 / (100 * s)) * (1 - u) - (2 / s) * u ^ 2 := by
    have hu2_le : u ^ 2 ≤ (1 / E) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le 2
    have h1 : -(1 / 2 : ℝ) * (1 / E) + (27 / (100 * s)) * (1 - 1 / E) -
        (2 / s) * (1 / E) ^ 2 ≤
        -(1 / 2 : ℝ) * u + (27 / (100 * s)) * (1 - u) - (2 / s) * u ^ 2 := by
      have hc1 : 0 ≤ (1 / 2 : ℝ) + 27 / (100 * s) := by positivity
      have hc2 : 0 ≤ 2 / s := by positivity
      nlinarith
    refine le_trans ?_ h1
    field_simp [hs_pos.ne', hE_pos.ne']
    ring_nf
    exact le_rfl
  let r : ℝ := s - 9 / 5
  have hr : 0 ≤ r := sub_nonneg.mpr hs_ge
  have hN1_id : -50 * s * E + 27 * (E - 1) * E - 200 =
      (886790443 / 25000000 : ℝ) +
        (242187731 / 312500 : ℝ) * r +
        (238124881 / 250000 : ℝ) * r ^ 2 +
        (7816027 / 12500 : ℝ) * r ^ 3 +
        (3031883 / 12000 : ℝ) * r ^ 4 +
        (98611 / 1500 : ℝ) * r ^ 5 +
        (4341 / 400 : ℝ) * r ^ 6 +
        (21 / 20 : ℝ) * r ^ 7 +
        (3 / 64 : ℝ) * r ^ 8 := by
    have hs_eq : s = 9 / 5 + r := by dsimp only [r]; ring
    dsimp only [E]
    rw [hs_eq]
    ring
  have hN1_pos : 0 < -50 * s * E + 27 * (E - 1) * E - 200 := by
    rw [hN1_id]
    positivity
  have hpos_lhs : 0 < ((-50 * s * E + 27 * (E - 1) * E - 200) / (100 * s * E ^ 2)) / S :=
    div_pos (div_pos hN1_pos (by positivity)) hS_pos
  exact hpos_lhs.trans_le ((div_le_div_of_nonneg_right hmono_u hS_pos.le).trans h_raw)

private lemma poly_N2_pos {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ 9 / 5) :
    0 < (11 / 25 + 21 / 80 * s + 7 / 80 * s ^ 2) * (3 + 4 * s) *
          (1 + (5 * s - 2 * s ^ 2) + (5 * s - 2 * s ^ 2) ^ 2 / 2 +
            (5 * s - 2 * s ^ 2) ^ 3 / 6 + (5 * s - 2 * s ^ 2) ^ 4 / 24) -
        (33 / 25 * s) *
          (1 + (5 * s - 2 * s ^ 2) + (5 * s - 2 * s ^ 2) ^ 2 / 2 +
            (5 * s - 2 * s ^ 2) ^ 3 / 6 + (5 * s - 2 * s ^ 2) ^ 4 / 24) -
        (251 / 50 * s) * (3 + 4 * s) := by
  let N2 : ℝ := (11 / 25 + 21 / 80 * s + 7 / 80 * s ^ 2) * (3 + 4 * s) *
        (1 + (5 * s - 2 * s ^ 2) + (5 * s - 2 * s ^ 2) ^ 2 / 2 +
          (5 * s - 2 * s ^ 2) ^ 3 / 6 + (5 * s - 2 * s ^ 2) ^ 4 / 24) -
      (33 / 25 * s) *
        (1 + (5 * s - 2 * s ^ 2) + (5 * s - 2 * s ^ 2) ^ 2 / 2 +
          (5 * s - 2 * s ^ 2) ^ 3 / 6 + (5 * s - 2 * s ^ 2) ^ 4 / 24) -
      (251 / 50 * s) * (3 + 4 * s)
  change 0 < N2
  by_cases hs_q : s ≤ 1 / 4
  · let q : ℝ := 1 / 4 - s
    have hq : 0 ≤ q := sub_nonneg.mpr hs_q
    have hid : (1 / 4 : ℝ) ^ 11 * N2 =
        (33 / 25 : ℝ) * q ^ 11 +
          (20339 / 1600 : ℝ) * s * q ^ 10 +
          (87353 / 1600 : ℝ) * s ^ 2 * q ^ 9 +
          (1409629 / 10240 : ℝ) * s ^ 3 * q ^ 8 +
          (69360677 / 307200 : ℝ) * s ^ 4 * q ^ 7 +
          (165405609 / 655360 : ℝ) * s ^ 5 * q ^ 6 +
          (7718571749 / 39321600 : ℝ) * s ^ 6 * q ^ 5 +
          (210512333 / 1966080 : ℝ) * s ^ 7 * q ^ 4 +
          (3241132807 / 78643200 : ℝ) * s ^ 8 * q ^ 3 +
          (593151303 / 52428800 : ℝ) * s ^ 9 * q ^ 2 +
          (454870231 / 209715200 : ℝ) * s ^ 10 * q +
          (12015357 / 52428800 : ℝ) * s ^ 11 := by
      dsimp only [N2, q]
      ring
    have hpos : 0 < (1 / 4 : ℝ) ^ 11 * N2 := by
      rw [hid]
      have hs11 : 0 < (12015357 / 52428800 : ℝ) * s ^ 11 := by positivity
      positivity
    nlinarith [show (0 : ℝ) < (1 / 4 : ℝ) ^ 11 by norm_num]
  · push Not at hs_q
    let p : ℝ := s - 1 / 4
    let q : ℝ := 9 / 5 - s
    have hp : 0 < p := sub_pos.mpr hs_q
    have hq : 0 ≤ q := sub_nonneg.mpr hs_le
    have hid : (31 / 20 : ℝ) ^ 11 * N2 =
        (12015357 / 52428800 : ℝ) * q ^ 11 +
          (4931348327 / 1048576000 : ℝ) * p * q ^ 10 +
          (157385104653 / 1310720000 : ℝ) * p ^ 2 * q ^ 9 +
          (10829638304051 / 9830400000 : ℝ) * p ^ 3 * q ^ 8 +
          (30597064534057 / 6144000000 : ℝ) * p ^ 4 * q ^ 7 +
          (63406202171389 / 4915200000 : ℝ) * p ^ 5 * q ^ 6 +
          (1037928159134199 / 51200000000 : ℝ) * p ^ 6 * q ^ 5 +
          (74250485450263 / 3840000000 : ℝ) * p ^ 7 * q ^ 4 +
          (431570924148001 / 40000000000 : ℝ) * p ^ 8 * q ^ 3 +
          (330007341262343 / 100000000000 : ℝ) * p ^ 9 * q ^ 2 +
          (2341343910391 / 5000000000 : ℝ) * p ^ 10 * q +
          (63700358973 / 3906250000 : ℝ) * p ^ 11 := by
      dsimp only [N2, p, q]
      ring
    have hpos : 0 < (31 / 20 : ℝ) ^ 11 * N2 := by
      rw [hid]
      have hp11 : 0 < (63700358973 / 3906250000 : ℝ) * p ^ 11 := by positivity
      positivity
    nlinarith [show (0 : ℝ) < (31 / 20 : ℝ) ^ 11 by norm_num]

private lemma bimodal_partialVoteShareLeft_pos_at_half_large {γ : ℝ} (hγ_ge : 5 / 36 ≤ γ) :
    0 < partialVoteShareLeft bimodalPDF expKernel γ (1 / 2) 1 := by
  have hγ : 0 < γ := by linarith
  let S : ℝ := Real.sqrt (2 * Real.pi)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  let s : ℝ := 1 / (4 * γ)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs_le : s ≤ 9 / 5 := by
    dsimp only [s]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hibp := partialVoteShareLeft_exp_eq_ibp bimodalVoterDensity.toPositiveC1Density hγ
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  simp only [bimodalVoterDensity_pdf] at hibp
  rw [show ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 by norm_num,
    show -(1 - (1 / 2 : ℝ)) / (2 * γ) = -s by dsimp only [s]; ring] at hibp
  let gp : ℝ → ℝ := fun x ↦ Real.exp (-2 * (x - 1) ^ 2) / S
  let gm : ℝ → ℝ := fun x ↦ Real.exp (-2 * (x + 1) ^ 2) / S
  have hgp_cont : Continuous gp :=
    (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).div_const S
  have hgm_cont : Continuous gm :=
    (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_id.add continuous_const).pow 2))).div_const S
  have hpdf_split : ∀ x : ℝ, bimodalPDF x = gp x + gm x := fun x ↦ by
    rw [bimodalPDF_eq, add_div]
  have hbdry_ge :
      ((11 / 25 : ℝ) / S) * Real.exp (-s) ≤
        (1 / 2 : ℝ) * bimodalPDF (3 / 4) * Real.exp (-s) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [bimodalPDF_eq, show (1 / 2 : ℝ) *
        ((Real.exp (-2 * (3 / 4 - 1 : ℝ) ^ 2) + Real.exp (-2 * (3 / 4 + 1 : ℝ) ^ 2)) / S) =
        ((1 / 2 : ℝ) * Real.exp (-(1 / 8 : ℝ)) +
          (1 / 2 : ℝ) * Real.exp (-(49 / 8 : ℝ))) / S by
      rw [show -2 * (3 / 4 - 1 : ℝ) ^ 2 = -(1 / 8 : ℝ) by norm_num,
        show -2 * (3 / 4 + 1 : ℝ) ^ 2 = -(49 / 8 : ℝ) by norm_num]; ring]
    exact div_le_div_of_nonneg_right
      (by linarith [half_exp_neg_eighth_ge, Real.exp_pos (-(49 / 8 : ℝ))]) hS_pos.le
  have hint_dom_half := (integrableOn_exp_sub_div_Iic hγ (1 / 2)).const_mul (2 / S)
  have hint_gp_half :
      IntegrableOn (fun x ↦ gp x * Real.exp ((x - 1 / 2) / γ)) (Iic (1 / 2)) volume := by
    refine hint_dom_half.mono'
      ((hgp_cont.mul (Real.continuous_exp.comp
        ((continuous_id.sub continuous_const).div_const γ))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
    have hgp_nn : 0 ≤ gp x := div_nonneg (Real.exp_pos _).le hS_pos.le
    have hgp_le : gp x ≤ 2 / S := by
      refine div_le_div_of_nonneg_right ?_ hS_pos.le
      have h1 : Real.exp (-2 * (x - 1) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - 1)])
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg hgp_nn (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hgp_le (Real.exp_pos _).le
  have hint_gm_half :
      IntegrableOn (fun x ↦ gm x * Real.exp ((x - 1 / 2) / γ)) (Iic (1 / 2)) volume := by
    refine hint_dom_half.mono'
      ((hgm_cont.mul (Real.continuous_exp.comp
        ((continuous_id.sub continuous_const).div_const γ))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
    have hgm_nn : 0 ≤ gm x := div_nonneg (Real.exp_pos _).le hS_pos.le
    have hgm_le : gm x ≤ 2 / S := by
      refine div_le_div_of_nonneg_right ?_ hS_pos.le
      have h1 : Real.exp (-2 * (x + 1) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x + 1)])
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg hgm_nn (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hgm_le (Real.exp_pos _).le
  have hiic_split :
      ∫ x in Iic (1 / 2 : ℝ), bimodalPDF x * Real.exp ((x - 1 / 2) / γ) =
        (∫ x in Iic (1 / 4 : ℝ), gp x * Real.exp ((x - 1 / 2) / γ)) +
          (∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), gp x * Real.exp ((x - 1 / 2) / γ)) +
          ∫ x in Iic (1 / 2 : ℝ), gm x * Real.exp ((x - 1 / 2) / γ) := by
    have hadd :
        ∫ x in Iic (1 / 2 : ℝ), bimodalPDF x * Real.exp ((x - 1 / 2) / γ) =
          (∫ x in Iic (1 / 2 : ℝ), gp x * Real.exp ((x - 1 / 2) / γ)) +
            ∫ x in Iic (1 / 2 : ℝ), gm x * Real.exp ((x - 1 / 2) / γ) := by
      rw [← integral_add hint_gp_half hint_gm_half]
      refine setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
      rw [hpdf_split x, add_mul]
    have hgp_sub := intervalIntegral.integral_Iic_sub_Iic (a := (1 / 4 : ℝ)) (b := (1 / 2 : ℝ))
      (hint_gp_half.mono_set (Iic_subset_Iic.mpr (by norm_num))) hint_gp_half
    linarith
  have hseg_ge_gp :
      ∫ x in (1 / 2 : ℝ)..(3 / 4 : ℝ), gp x * Real.exp (-(x - 1 / 2) / γ) ≤
        ∫ x in Icc (1 / 2 : ℝ) (3 / 4 : ℝ), bimodalPDF x * Real.exp (-(x - 1 / 2) / γ) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((hgp_cont.mul (Real.continuous_exp.comp
        (((continuous_id.sub continuous_const).neg).div_const γ))).intervalIntegrable _ _)
      ((continuous_bimodalPDF.mul (Real.continuous_exp.comp
        (((continuous_id.sub continuous_const).neg).div_const γ))).intervalIntegrable _ _)
      fun x _ ↦ mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [hpdf_split x]
    linarith [show 0 ≤ gm x from div_nonneg (Real.exp_pos _).le hS_pos.le]
  have hsym_ge :
      ((21 / 10 : ℝ) / S) * (s / 8 + s ^ 2 / 24) * Real.exp (-s) ≤
        γ⁻¹ * ((∫ x in (1 / 2 : ℝ)..(3 / 4 : ℝ), gp x * Real.exp (-(x - 1 / 2) / γ)) -
          ∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), gp x * Real.exp ((x - 1 / 2) / γ)) := by
    have hsub_pos :
        ∫ x in (1 / 2 : ℝ)..(3 / 4 : ℝ), gp x * Real.exp (-(x - 1 / 2) / γ) =
          ∫ t in (0 : ℝ)..(1 / 4 : ℝ), gp (t + 1 / 2) * Real.exp (-t / γ) := by
      have hc := intervalIntegral.integral_comp_add_right
        (fun x ↦ gp x * Real.exp (-(x - 1 / 2) / γ)) (1 / 2) (a := 0) (b := 1 / 4)
      rw [show (0 : ℝ) + 1 / 2 = 1 / 2 by norm_num,
        show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [add_sub_cancel_right]
    have hsub_neg :
        ∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), gp x * Real.exp ((x - 1 / 2) / γ) =
          ∫ t in (0 : ℝ)..(1 / 4 : ℝ), gp (1 / 2 - t) * Real.exp (-t / γ) := by
      have hc := intervalIntegral.integral_comp_sub_left
        (fun x ↦ gp x * Real.exp ((x - 1 / 2) / γ)) (1 / 2) (a := 0) (b := 1 / 4)
      rw [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num,
        show (1 / 2 : ℝ) - 0 = 1 / 2 by norm_num] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      congr 2
      ring
    have hcont1 : Continuous (fun t : ℝ ↦ gp (t + 1 / 2) * Real.exp (-t / γ)) :=
      (hgp_cont.comp (continuous_id.add continuous_const)).mul
        (Real.continuous_exp.comp (continuous_id.neg.div_const γ))
    have hcont2 : Continuous (fun t : ℝ ↦ gp (1 / 2 - t) * Real.exp (-t / γ)) :=
      (hgp_cont.comp (continuous_const.sub continuous_id)).mul
        (Real.continuous_exp.comp (continuous_id.neg.div_const γ))
    rw [hsub_pos, hsub_neg, ← intervalIntegral.integral_sub
      (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
    have hpt_sym : ∀ t ∈ Icc (0 : ℝ) (1 / 4),
        (((21 / 10 : ℝ) / S) * t) * Real.exp (-t / γ) ≤
          gp (t + 1 / 2) * Real.exp (-t / γ) - gp (1 / 2 - t) * Real.exp (-t / γ) := by
      intro t ht
      rw [← sub_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      dsimp only [gp]
      rw [← sub_div, mul_comm ((21 / 10 : ℝ) / S) t, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hS_pos.le
      have hexp_diff :
          Real.exp (-2 * (t + 1 / 2 - 1) ^ 2) - Real.exp (-2 * (1 / 2 - t - 1) ^ 2) =
            Real.exp (-1 / 2 - 2 * t ^ 2) * (Real.exp (2 * t) - Real.exp (-(2 * t))) := by
        rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
        congr 1 <;> congr 1 <;> ring
      rw [hexp_diff]
      have h1 : Real.exp (-(5 / 8 : ℝ)) ≤ Real.exp (-1 / 2 - 2 * t ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
      have h2 : 4 * t ≤ Real.exp (2 * t) - Real.exp (-(2 * t)) := by
        linarith [two_mul_le_exp_sub_exp_neg (by linarith [ht.1] : 0 ≤ 2 * t)]
      calc t * (21 / 10 : ℝ)
          ≤ t * (4 * Real.exp (-(5 / 8 : ℝ))) :=
            mul_le_mul_of_nonneg_left four_exp_neg_five_eighths_ge ht.1
        _ = Real.exp (-(5 / 8 : ℝ)) * (4 * t) := by ring
        _ ≤ Real.exp (-1 / 2 - 2 * t ^ 2) * (Real.exp (2 * t) - Real.exp (-(2 * t))) :=
            mul_le_mul h1 h2 (by linarith [ht.1]) (Real.exp_pos _).le
    have hcont_lhs : Continuous (fun t : ℝ ↦ (((21 / 10 : ℝ) / S) * t) * Real.exp (-t / γ)) :=
      (continuous_const.mul continuous_id).mul
        (Real.continuous_exp.comp (continuous_id.neg.div_const γ))
    have hint_mono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (hcont_lhs.intervalIntegrable (μ := volume) 0 (1 / 4))
      ((hcont1.sub hcont2).intervalIntegrable (μ := volume) 0 (1 / 4))
      hpt_sym
    have hftc_t : ∫ t in (0 : ℝ)..(1 / 4 : ℝ), t * Real.exp (-t / γ) =
        γ ^ 2 * Real.exp (-s) * (Real.exp s - 1 - s) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) (1 / 4 : ℝ),
          HasDerivAt (fun x : ℝ ↦ -γ * (x + γ) * Real.exp (-x / γ))
            (t * Real.exp (-t / γ)) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ ↦ x + γ) 1 t := (hasDerivAt_id' t).add_const γ
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / γ))
            (Real.exp (-t / γ) * (-1 / γ)) t := by
          simpa using (((hasDerivAt_id' t).neg).div_const γ).exp
        have h3 := (h1.mul h2).const_mul (-γ)
        refine h3.congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring) |>.congr_deriv ?_
        field_simp [hγ.ne']
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.mul
          (Real.continuous_exp.comp (continuous_id.neg.div_const γ))).intervalIntegrable _ _)]
      have hexp0 : -(0 : ℝ) / γ = 0 := by ring
      have hexp1 : -(1 / 4 : ℝ) / γ = -s := by dsimp only [s]; ring
      rw [hexp0, hexp1, Real.exp_zero, mul_sub, mul_sub,
        mul_assoc (γ ^ 2) (Real.exp (-s)) (Real.exp s), ← Real.exp_add, neg_add_cancel,
        Real.exp_zero]
      dsimp only [s]
      field_simp [hγ.ne']
      ring
    have hrw_int :
        (∫ t in (0 : ℝ)..(1 / 4 : ℝ), (((21 / 10 : ℝ) / S) * t) * Real.exp (-t / γ)) =
          ((21 / 10 : ℝ) / S) * ∫ t in (0 : ℝ)..(1 / 4 : ℝ), t * Real.exp (-t / γ) := by
      simp_rw [mul_assoc]
      exact intervalIntegral.integral_const_mul _ _
    rw [hrw_int, hftc_t] at hint_mono
    have htaylor_s : s ^ 2 / 2 + s ^ 3 / 6 ≤ Real.exp s - 1 - s := by
      linarith [taylor_exp_four hs_pos.le, show 0 ≤ s ^ 4 / 24 by positivity]
    have hγ_s : γ = 1 / (4 * s) := by dsimp only [s]; field_simp [hγ.ne']
    have hstep1 :
        ((21 / 10 : ℝ) / S) * (s / 8 + s ^ 2 / 24) * Real.exp (-s) ≤
          γ⁻¹ * (((21 / 10 : ℝ) / S) * (γ ^ 2 * Real.exp (-s) * (Real.exp s - 1 - s))) := by
      have heq :
          ((21 / 10 : ℝ) / S) * (s / 8 + s ^ 2 / 24) * Real.exp (-s) =
            γ⁻¹ * (((21 / 10 : ℝ) / S) * (γ ^ 2 * Real.exp (-s) * (s ^ 2 / 2 + s ^ 3 / 6))) := by
        rw [hγ_s]
        field_simp [hS_pos.ne', hs_pos.ne']
        ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hγ.le)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left htaylor_s (by positivity)
    exact hstep1.trans (mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hγ.le))
  have hgp_tail_le :
      γ⁻¹ * ∫ x in Iic (1 / 4 : ℝ), gp x * Real.exp ((x - 1 / 2) / γ) ≤
        (((33 / 25 : ℝ) * s / (3 + 4 * s)) / S) * Real.exp (-s) := by
    let γ' : ℝ := γ / (3 * γ + 1)
    have hγ'_pos : 0 < γ' := by dsimp only [γ']; positivity
    have hint_dom := (integrableOn_exp_sub_div_Iic hγ'_pos (1 / 4)).const_mul
      ((Real.exp (-(9 / 8 : ℝ)) / S) * Real.exp (-s))
    have hmono := setIntegral_mono_on
      (hint_gp_half.mono_set (Iic_subset_Iic.mpr (by norm_num))) hint_dom measurableSet_Iic
      fun x _ ↦ ?_
    · rw [integral_const_mul, integral_Iic_exp_sub_div hγ'_pos (1 / 4)] at hmono
      have hγ_s : γ = 1 / (4 * s) := by dsimp only [s]; field_simp [hγ.ne']
      calc γ⁻¹ * ∫ x in Iic (1 / 4 : ℝ), gp x * Real.exp ((x - 1 / 2) / γ)
          ≤ γ⁻¹ * (((Real.exp (-(9 / 8 : ℝ)) / S) * Real.exp (-s)) * γ') :=
            mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hγ.le)
        _ ≤ γ⁻¹ * ((((33 / 100 : ℝ) / S) * Real.exp (-s)) * γ') := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hγ.le)
            refine mul_le_mul_of_nonneg_right ?_ hγ'_pos.le
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right exp_neg_nine_eighths_le hS_pos.le) (Real.exp_pos _).le
        _ = (((33 / 25 : ℝ) * s / (3 + 4 * s)) / S) * Real.exp (-s) := by
            dsimp only [γ']
            rw [hγ_s]
            have h34 : 3 + 4 * s ≠ 0 := by positivity
            field_simp [hS_pos.ne', hs_pos.ne', h34]
            ring
    · dsimp only [gp, γ']
      have hexp_le : -2 * (x - 1) ^ 2 + (x - 1 / 2) / γ ≤
          -(9 / 8 : ℝ) + -s + (x - 1 / 4) / (γ / (3 * γ + 1)) := by
        dsimp only [s]
        have h3g : 3 * γ + 1 ≠ 0 := by positivity
        rw [div_div_eq_mul_div, show (x - 1 / 4) * (3 * γ + 1) / γ =
          3 * (x - 1 / 4) + (x - 1 / 4) / γ by field_simp [hγ.ne']]
        have hsq : 0 ≤ 2 * (x - 1 / 4) ^ 2 := by positivity
        have hid : (-2 * (x - 1) ^ 2 + (x - 1 / 2) / γ) -
            (-(9 / 8 : ℝ) + -(1 / (4 * γ)) + (3 * (x - 1 / 4) + (x - 1 / 4) / γ)) =
            -2 * (x - 1 / 4) ^ 2 := by
          field_simp [hγ.ne']
          ring
        linarith
      calc Real.exp (-2 * (x - 1) ^ 2) / S * Real.exp ((x - 1 / 2) / γ)
          = Real.exp (-2 * (x - 1) ^ 2 + (x - 1 / 2) / γ) / S := by
            rw [Real.exp_add]; ring
        _ ≤ Real.exp (-(9 / 8 : ℝ) + -s + (x - 1 / 4) / (γ / (3 * γ + 1))) / S :=
            div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) hS_pos.le
        _ = (Real.exp (-(9 / 8 : ℝ)) / S) * Real.exp (-s) *
              Real.exp ((x - 1 / 4) / (γ / (3 * γ + 1))) := by
            rw [Real.exp_add, Real.exp_add]; ring
  let w : ℝ := 5 * s - 2 * s ^ 2
  have hw_nonneg : 0 ≤ w := by dsimp only [w]; nlinarith [hs_pos.le, hs_le]
  let D : ℝ := 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hgm_all_le :
      γ⁻¹ * ∫ x in Iic (1 / 2 : ℝ), gm x * Real.exp ((x - 1 / 2) / γ) ≤
        (((251 / 50 : ℝ) * s / D) / S) * Real.exp (-s) := by
    let μ : ℝ := -1 + s
    have hfun_eq : (fun x ↦ gm x * Real.exp ((x - 1 / 2) / γ)) =
        fun x ↦ ((1 / 2 : ℝ) * Real.exp (-s - w)) *
          ProbabilityTheory.gaussianPDFReal μ (1 / 4) x := by
      ext x
      dsimp only [gm, S, μ, w, s]
      rw [ProbabilityTheory.gaussianPDFReal_def]
      have hv : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
      have hsqrt : Real.sqrt (2 * Real.pi * ((1 / 4 : ℝ≥0) : ℝ)) =
          Real.sqrt (2 * Real.pi) / 2 := by
        rw [hv, show 2 * Real.pi * (1 / 4 : ℝ) = (2 * Real.pi) * (1 / 2) ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), mul_one_div]
      have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
      rw [hsqrt, hv]
      dsimp only
      have hexp_id : -2 * (x + 1) ^ 2 + (x - 1 / 2) / γ =
          (-(1 / (4 * γ)) - (5 * (1 / (4 * γ)) - 2 * (1 / (4 * γ)) ^ 2)) +
            -(x - (-1 + 1 / (4 * γ))) ^ 2 / (2 * (1 / 4 : ℝ)) := by
        field_simp [hγ.ne']
        ring
      have hlhs : Real.exp (-2 * (x + 1) ^ 2) / Real.sqrt (2 * Real.pi) *
          Real.exp ((x - 1 / 2) / γ) =
          Real.exp (-2 * (x + 1) ^ 2 + (x - 1 / 2) / γ) / Real.sqrt (2 * Real.pi) := by
        rw [Real.exp_add]; ring
      rw [hlhs, hexp_id, Real.exp_add]
      field_simp [hsqrt_ne]
    have hint_gauss : Integrable (fun x ↦
        ((1 / 2 : ℝ) * Real.exp (-s - w)) *
          ProbabilityTheory.gaussianPDFReal μ (1 / 4) x) volume :=
      (ProbabilityTheory.integrable_gaussianPDFReal μ (1 / 4)).const_mul _
    have hle_full : ∫ x in Iic (1 / 2 : ℝ), gm x * Real.exp ((x - 1 / 2) / γ) ≤
        (1 / 2 : ℝ) * Real.exp (-s - w) := by
      rw [hfun_eq]
      calc ∫ x in Iic (1 / 2 : ℝ),
              ((1 / 2 : ℝ) * Real.exp (-s - w)) * ProbabilityTheory.gaussianPDFReal μ (1 / 4) x
          ≤ ∫ x, ((1 / 2 : ℝ) * Real.exp (-s - w)) *
              ProbabilityTheory.gaussianPDFReal μ (1 / 4) x :=
            setIntegral_le_integral hint_gauss (Eventually.of_forall fun x ↦
              mul_nonneg (by positivity)
                (ProbabilityTheory.gaussianPDFReal_nonneg μ (1 / 4) x))
        _ = (1 / 2 : ℝ) * Real.exp (-s - w) := by
            rw [integral_const_mul,
              ProbabilityTheory.integral_gaussianPDFReal_eq_one μ (by norm_num), mul_one]
    have hexp_w : Real.exp (-w) ≤ 1 / D := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ hD_pos (taylor_exp_four hw_nonneg)
    have hS_le : (1 / 2 : ℝ) ≤ (251 / 200 : ℝ) / S := by
      rw [le_div_iff₀ hS_pos]
      linarith [sqrt_two_pi_le_251_div_100]
    have hγ_s : γ⁻¹ = 4 * s := by dsimp only [s]; field_simp [hγ.ne']
    calc γ⁻¹ * ∫ x in Iic (1 / 2 : ℝ), gm x * Real.exp ((x - 1 / 2) / γ)
        ≤ (4 * s) * ((1 / 2 : ℝ) * Real.exp (-s - w)) := by
          rw [← hγ_s]
          exact mul_le_mul_of_nonneg_left hle_full (inv_nonneg.mpr hγ.le)
      _ = (4 * s) * (1 / 2 : ℝ) * Real.exp (-w) * Real.exp (-s) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ (4 * s) * ((251 / 200 : ℝ) / S) * (1 / D) * Real.exp (-s) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hS_le (by positivity)) hexp_w
            (Real.exp_pos _).le (by positivity)
      _ = (((251 / 50 : ℝ) * s / D) / S) * Real.exp (-s) := by
          field_simp [hS_pos.ne', hD_pos.ne']
          ring
  have hcomb :
      ((11 / 25 + 21 / 80 * s + 7 / 80 * s ^ 2 -
          (33 / 25 * s) / (3 + 4 * s) - (251 / 50 * s) / D) / S) * Real.exp (-s) ≤
        partialVoteShareLeft bimodalPDF expKernel γ (1 / 2) 1 := by
    rw [expKernel_def, hibp, hiic_split]
    have hinner :
        ((∫ x in (1 / 2 : ℝ)..(3 / 4 : ℝ), gp x * Real.exp (-(x - 1 / 2) / γ)) -
            ∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), gp x * Real.exp ((x - 1 / 2) / γ)) -
          (∫ x in Iic (1 / 4 : ℝ), gp x * Real.exp ((x - 1 / 2) / γ)) -
          (∫ x in Iic (1 / 2 : ℝ), gm x * Real.exp ((x - 1 / 2) / γ)) ≤
        (∫ x in Icc (1 / 2 : ℝ) (3 / 4 : ℝ), bimodalPDF x * Real.exp (-(x - 1 / 2) / γ)) -
          ((∫ x in Iic (1 / 4 : ℝ), gp x * Real.exp ((x - 1 / 2) / γ)) +
            (∫ x in (1 / 4 : ℝ)..(1 / 2 : ℝ), gp x * Real.exp ((x - 1 / 2) / γ)) +
            ∫ x in Iic (1 / 2 : ℝ), gm x * Real.exp ((x - 1 / 2) / γ)) := by
      linarith [hseg_ge_gp]
    have hstep1 := sub_le_sub (sub_le_sub hsym_ge hgp_tail_le) hgm_all_le
    rw [← mul_sub, ← mul_sub] at hstep1
    have hstep2 := hstep1.trans (mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hγ.le))
    have h2 :
        ((11 / 25 + 21 / 80 * s + 7 / 80 * s ^ 2 -
            (33 / 25 * s) / (3 + 4 * s) - (251 / 50 * s) / D) / S) * Real.exp (-s) =
          ((11 / 25 : ℝ) / S) * Real.exp (-s) +
            (((21 / 10 : ℝ) / S) * (s / 8 + s ^ 2 / 24) * Real.exp (-s) -
              (((33 / 25 : ℝ) * s / (3 + 4 * s)) / S) * Real.exp (-s) -
              (((251 / 50 : ℝ) * s / D) / S) * Real.exp (-s)) := by
      ring
    rw [h2]
    exact add_le_add hbdry_ge hstep2
  have hnum_pos := poly_N2_pos hs_pos hs_le
  have hfrac_pos :
      0 < 11 / 25 + 21 / 80 * s + 7 / 80 * s ^ 2 -
        (33 / 25 * s) / (3 + 4 * s) - (251 / 50 * s) / D := by
    have h34_pos : 0 < 3 + 4 * s := by positivity
    have hrew :
        11 / 25 + 21 / 80 * s + 7 / 80 * s ^ 2 -
          (33 / 25 * s) / (3 + 4 * s) - (251 / 50 * s) / D =
        ((11 / 25 + 21 / 80 * s + 7 / 80 * s ^ 2) * (3 + 4 * s) * D -
          (33 / 25 * s) * D - (251 / 50 * s) * (3 + 4 * s)) / ((3 + 4 * s) * D) := by
      field_simp [h34_pos.ne', hD_pos.ne']
    rw [hrew]
    exact div_pos hnum_pos (mul_pos h34_pos hD_pos)
  exact (mul_pos (div_pos hfrac_pos hS_pos) (Real.exp_pos _)).trans_le hcomb

/-- For the bimodal voter density with exponential loyalty kernel,
$\partial S_L / \partial \ell(1/2, 1) > 0$ for every $\gamma > 0$. -/
theorem bimodal_partialVoteShareLeft_pos_at_half {γ : ℝ} (hγ : 0 < γ) :
    0 < partialVoteShareLeft bimodalPDF expKernel γ (1 / 2) 1 := by
  by_cases h : γ ≤ 5 / 36
  · exact bimodal_partialVoteShareLeft_pos_at_half_small hγ h
  · exact bimodal_partialVoteShareLeft_pos_at_half_large (by linarith)

private lemma bimodal_not_continuousOn_stoppedLimit1D_of_no_equilibrium {α y : ℝ} (hα : 0 < α)
    (hy : y ∈ Ioo (-(1 / 2 : ℝ)) 1)
    (hno_eq : ∀ γ > 0, partialVoteShareLeft bimodalPDF expKernel γ y 1 ≠ 0) :
    ¬ ContinuousOn
      (fun γ ↦ stoppedLimit1D bimodalVoterDensity.toPositiveC1Density α γ 1 (-1))
      (Ioi 0) := by
  intro hcont
  let L : ℝ → ℝ := fun γ ↦ stoppedLimit1D bimodalVoterDensity.toPositiveC1Density α γ 1 (-1)
  have hself : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨γ₁, hγ₁_pos, hγ₁_mem, _⟩ :=
    (hself.and (bimodal_eventually_stoppedLimit1D_mem_Icc hα)).exists
  let γ₂ : ℝ := max 200 (γ₁ + 1)
  have hγ₁_lt_γ₂ : γ₁ < γ₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hL_γ₁ : L γ₁ ≤ y := hγ₁_mem.2.trans hy.1.le
  have hL_γ₂ : y ≤ L γ₂ := by
    have heq2 : L γ₂ = 1 := bimodal_stoppedLimit1D_eq_one_of_ge hα (le_max_left _ _)
    linarith [hy.2]
  have hIcc_sub : Icc γ₁ γ₂ ⊆ Ioi 0 := fun γ hγ ↦ lt_of_lt_of_le hγ₁_pos hγ.1
  obtain ⟨γstar, hγstar_mem, hL_γstar⟩ :=
    intermediate_value_Icc hγ₁_lt_γ₂.le (hcont.mono hIcc_sub) ⟨hL_γ₁, hL_γ₂⟩
  dsimp only at hL_γstar
  have hγstar_pos : 0 < γstar := hIcc_sub hγstar_mem
  have hne_one : L γstar ≠ 1 := by
    dsimp only [L]
    rw [hL_γstar]
    exact hy.2.ne
  have hIci : Ici (0 : ℝ) ⊆
      oneCandidateSolInterval bimodalVoterDensity.toPositiveC1Density α γstar 1 (-1) := by
    by_contra hnot
    apply hne_one
    dsimp only [L]
    rw [stoppedLimit1D_apply]
    split_ifs
    rfl
  have ⟨L₀, hL₀⟩ :
      ∃ L₀, Tendsto
        (oneCandidateMaxSol bimodalVoterDensity.toPositiveC1Density α γstar 1 (-1))
        atTop (𝓝 L₀) := by
    rcases oneCandidate_monotone_of_Ici bimodalVoterDensity.toPositiveC1Density α hγstar_pos
        (by norm_num : (-1 : ℝ) < 1) hIci with hmono | nanti
    · exact scalarODE_tendsto_of_monotoneOn_Ici hmono fun t ht ↦
        (oneCandidateMaxSol_lt bimodalVoterDensity.toPositiveC1Density α hγstar_pos
          (by norm_num : (-1 : ℝ) < 1) (hIci ht)).le
    · refine scalarODE_tendsto_of_antitoneOn_Ici nanti (A := -(4 + 1 / γstar)) fun t ht ↦ ?_
      have hB_lt : -(4 + 1 / γstar) < (-1 : ℝ) := by
        have : 0 < 1 / γstar := one_div_pos.mpr hγstar_pos
        linarith
      have hposB := bimodal_partialVoteShareLeft_pos_at_neg_barrier hγstar_pos
      have hgt := scalarODE_gt_barrier_of_field_pos (U := Iio (1 : ℝ))
        (v := oneCandidateField bimodalVoterDensity.toPositiveC1Density α γstar 1)
        (x := oneCandidateMaxSol bimodalVoterDensity.toPositiveC1Density α γstar 1 (-1))
        (by
          rw [oneCandidateField_apply, bimodalVoterDensity_pdf]
          exact mul_pos hα hposB)
        (oneCandidateSolInterval_ordConnected
          bimodalVoterDensity.toPositiveC1Density α γstar 1 (-1))
        (zero_mem_oneCandidateSolInterval bimodalVoterDensity.toPositiveC1Density α γstar 1 (-1))
        (by rw [oneCandidateMaxSol_zero]; exact hB_lt)
        (fun s hs ↦ ⟨oneCandidateMaxSol_lt bimodalVoterDensity.toPositiveC1Density α hγstar_pos
            (by norm_num : (-1 : ℝ) < 1) hs,
          oneCandidateMaxSol_hasDerivAt bimodalVoterDensity.toPositiveC1Density α hγstar_pos
            (by norm_num : (-1 : ℝ) < 1) hs⟩)
        t ⟨hIci ht, ht⟩
      exact hgt.le
  have heq_zero := partialVoteShareLeft_stoppedLimit1D_eq_zero_of_tendsto
    bimodalVoterDensity.toPositiveC1Density hα hγstar_pos (by norm_num : (-1 : ℝ) < 1)
    hIci hL₀
  simp only [bimodalVoterDensity_pdf] at heq_zero
  rw [hL_γstar] at heq_zero
  exact hno_eq γstar hγstar_pos heq_zero

/-- **Discontinuity of $\ell_\infty(\gamma)$ for the bimodal electorate**: for every $\alpha > 0$,
$L$'s final position $\gamma \mapsto \ell_\infty(\gamma)$ starting from $\ell(0) = -1$ with $r = 1$
fixed is discontinuous on $(0, \infty)$. -/
theorem bimodal_not_continuousOn_stoppedLimit1D {α : ℝ} (hα : 0 < α) :
    ¬ ContinuousOn
      (fun γ ↦ stoppedLimit1D bimodalVoterDensity.toPositiveC1Density α γ 1 (-1))
      (Ioi 0) :=
  bimodal_not_continuousOn_stoppedLimit1D_of_no_equilibrium hα
    ⟨by norm_num, by norm_num⟩
    fun _ hγ ↦ (bimodal_partialVoteShareLeft_pos_at_half hγ).ne'

/-- **Unimodal interior equilibrium trapping**: for the unimodal standard normal voter density
with exponential loyalty kernel, for every $\alpha > 0$ and all sufficiently small $\gamma > 0$,
the trajectory starting at $\ell(0) = -1$ with $r = 1$ fixed remains inside $[-1, 1/2]$ and
converges to an interior equilibrium $\ell_\infty \in [-1, 1/2]$ rather than coalescing at $1$. -/
theorem unimodal_eventually_stoppedLimit1D_mem_Icc {α : ℝ} (hα : 0 < α) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      stoppedLimit1D unimodalVoterDensity.toPositiveC1Density α γ 1 (-1) ∈
          Icc (-1 : ℝ) (1 / 2 : ℝ) ∧
        partialVoteShareLeft unimodalPDF expKernel γ
          (stoppedLimit1D unimodalVoterDensity.toPositiveC1Density α γ 1 (-1)) 1 = 0 := by
  have hd_neg1 : 0 < deriv unimodalPDF (-1) := by
    rw [deriv_unimodalPDF_eq]
    have := unimodalPDF_pos (-1)
    linarith
  have hd_half : deriv unimodalPDF (1 / 2 : ℝ) < 0 := by
    rw [deriv_unimodalPDF_eq]
    have := unimodalPDF_pos (1 / 2 : ℝ)
    linarith
  have hpos_neg1 := eventually_partialVoteShareLeft_pos_of_deriv_pos
    unimodalVoterDensity.toPositiveC1Density expLoyaltyKernel
    (by norm_num : (-1 : ℝ) < 1) (by simpa [unimodalVoterDensity_pdf] using hd_neg1)
  have hneg_half := eventually_partialVoteShareLeft_neg_of_deriv_neg
    unimodalVoterDensity.toPositiveC1Density expLoyaltyKernel
    (by norm_num : (1 / 2 : ℝ) < 1) (by simpa [unimodalVoterDensity_pdf] using hd_half)
  filter_upwards [self_mem_nhdsWithin, hpos_neg1, hneg_half] with γ (hγ : 0 < γ) hp hn
  simp only [unimodalVoterDensity_pdf, expLoyaltyKernel_kernel] at hp hn
  obtain ⟨_, _, _, hmem, heq⟩ := oneCandidate_mem_Icc_of_nonneg_nonpos
    unimodalVoterDensity.toPositiveC1Density hα hγ le_rfl
    (by norm_num : (-1 : ℝ) < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
    (by simpa [unimodalVoterDensity_pdf] using hp.le)
    (by simpa [unimodalVoterDensity_pdf] using hn.le)
  simp only [unimodalVoterDensity_pdf] at heq
  exact ⟨hmem, heq⟩

end Papers.arxiv_2302_07993
