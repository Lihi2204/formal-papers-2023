module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fattah Sakuldee, Behnam Tonekaboni, "Noise
   Decoupling for State Transfer in Continuous Variable Systems", arXiv:2307.02059 (v4),
   https://arxiv.org/abs/2307.02059v4. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02059.FiniteGroupDD
public import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Ergodic Path-Dependent Dynamical Decoupling

Ergodic decoupling convergence theorems for `arXiv:2307.02059v4`:

* Linearity of `groupAverageOp` (`groupAverageOp_add`, `groupAverageOp_smul`,
  `groupAverageOp_sum`).
* Birkhoff ergodic limit for bounded complex observables via
  `Ergodic.ae_tendsto_birkhoffAverage_integral`.
* Almost-sure operator-norm convergence `ae_tendsto_orderedProd_ddCycleStep_ergodic` and
  trace-class CPTP convergence `ae_tendsto_unitaryConjCLM_orderedProd_ddCycleStep_ergodic`
  (Sec. 3.4, `main.tex:435–443`, Eqs. `(59)–(60)`).

## Main declarations

* `Papers.arxiv_2307_02059.groupAverageOp_add`, `groupAverageOp_smul`, `groupAverageOp_sum`
* `Papers.arxiv_2307_02059.ae_tendsto_orderedProd_ddCycleStep_ergodic`
* `Papers.arxiv_2307_02059.ae_tendsto_unitaryConjCLM_orderedProd_ddCycleStep_ergodic`

## Source correspondence

* `sec:DD-picture-for-D` (`main.tex:435–443`, Eqs. `(59)–(60)`):
  `ae_tendsto_orderedProd_ddCycleStep_ergodic`,
  `ae_tendsto_unitaryConjCLM_orderedProd_ddCycleStep_ergodic`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open MeasureTheory Filter Topology ContinuousLinearMap TauCeti
open Compat
open scoped InnerProductSpace

section ErgodicDD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G : Type*} [Fintype G]

omit [CompleteSpace H] in
theorem groupAverageOp_add (ρ : G → (H ≃ₗᵢ[ℂ] H)) (A B : H →L[ℂ] H) :
    groupAverageOp ρ (A + B) = groupAverageOp ρ A + groupAverageOp ρ B := by
  rw [groupAverageOp_def, groupAverageOp_def, groupAverageOp_def]
  simp only [comp_add, add_comp, Finset.sum_add_distrib, smul_add]

omit [CompleteSpace H] in
theorem groupAverageOp_smul (ρ : G → (H ≃ₗᵢ[ℂ] H)) (c : ℂ) (A : H →L[ℂ] H) :
    groupAverageOp ρ (c • A) = c • groupAverageOp ρ A := by
  rw [groupAverageOp_def, groupAverageOp_def]
  simp only [comp_smul, smul_comp, ← Finset.smul_sum, smul_comm c]

omit [CompleteSpace H] in
theorem groupAverageOp_sum {ι : Type*} (s : Finset ι) (ρ : G → (H ≃ₗᵢ[ℂ] H))
    (f : ι → (H →L[ℂ] H)) :
    groupAverageOp ρ (∑ i ∈ s, f i) = ∑ i ∈ s, groupAverageOp ρ (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [groupAverageOp_def]
    simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, groupAverageOp_add, ih, Finset.sum_insert hi]

variable [Nonempty G]

private lemma ae_tendsto_complex_birkhoffAverage {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Ω → Ω} (hS : Ergodic S μ)
    {c : Ω → ℂ} (hc_meas : Measurable c) {C : ℝ} (hc_bound : ∀ ω, ‖c ω‖ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun Q : ℕ ↦ ((Q : ℂ)⁻¹) • ∑ q ∈ Finset.range Q, c ((S^[q]) ω))
      atTop (𝓝 (∫ y, c y ∂μ)) := by
  have hc_int : Integrable c μ :=
    Integrable.of_bound hc_meas.aestronglyMeasurable C (ae_of_all μ hc_bound)
  have hre_int : Integrable (fun ω ↦ (c ω).re) μ := Complex.reCLM.integrable_comp hc_int
  have him_int : Integrable (fun ω ↦ (c ω).im) μ := Complex.imCLM.integrable_comp hc_int
  have hre_ae := hS.ae_tendsto_birkhoffAverage_integral hre_int
  have him_ae := hS.ae_tendsto_birkhoffAverage_integral him_int
  filter_upwards [hre_ae, him_ae] with ω hre him
  have hint_re : ∫ y, (c y).re ∂μ = (∫ y, c y ∂μ).re :=
    Complex.reCLM.integral_comp_comm hc_int
  have hint_im : ∫ y, (c y).im ∂μ = (∫ y, c y ∂μ).im :=
    Complex.imCLM.integral_comp_comm hc_int
  rw [hint_re] at hre
  rw [hint_im] at him
  have hre_c := Complex.continuous_ofReal.continuousAt.tendsto.comp hre
  have him_c := (Complex.continuous_ofReal.continuousAt.tendsto.comp him).const_mul Complex.I
  have hcomb := hre_c.add him_c
  have hlim : ((((∫ y, c y ∂μ).re : ℝ) : ℂ) + Complex.I * (((∫ y, c y ∂μ).im : ℝ) : ℂ)) =
      ∫ y, c y ∂μ := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [hlim] at hcomb
  refine hcomb.congr fun Q ↦ ?_
  simp only [Function.comp_apply, birkhoffAverage, birkhoffSum, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  rw [mul_left_comm Complex.I ((Q : ℂ)⁻¹), ← mul_add]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mul_comm Complex.I, Complex.re_add_im]

private lemma tendsto_div_mul_div_self_atTop (M : ℕ) (hM : 0 < M) :
    Tendsto (fun n : ℕ ↦ (((n / M : ℕ) : ℂ) * (M : ℂ)) / (n : ℂ)) atTop (𝓝 1) := by
  have hreal : Tendsto (fun n : ℕ ↦ (((n / M : ℕ) : ℝ) * (M : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
    have hbound : ∀ n : ℕ, 1 ≤ n →
        |(((n / M : ℕ) : ℝ) * (M : ℝ)) / (n : ℝ) - 1| ≤ (M : ℝ) / (n : ℝ) := fun n hn1 ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hdiv : n = M * (n / M) + n % M := (Nat.div_add_mod n M).symm
      have hmod : (n % M : ℕ) < M := Nat.mod_lt n hM
      have hreal_eq : (((n / M : ℕ) : ℝ) * (M : ℝ)) / (n : ℝ) - 1 =
          -((n % M : ℕ) : ℝ) / (n : ℝ) := by
        have hcast : (n : ℝ) = (M : ℝ) * ((n / M : ℕ) : ℝ) + ((n % M : ℕ) : ℝ) := by
          exact_mod_cast hdiv
        field_simp [hn_pos.ne']
        linarith
      rw [hreal_eq, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hmod.le) hn_pos.le
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa [div_eq_mul_inv] using tendsto_inv_atTop_nhds_zero_nat.const_mul (M : ℝ))
    filter_upwards [eventually_ge_atTop 1] with n hn1
    simpa [Real.norm_eq_abs, div_eq_mul_inv] using hbound n hn1
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  simpa [Function.comp_def, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_one] using hc

private lemma tendsto_nat_div_const_atTop (M : ℕ) (hM : 0 < M) :
    Tendsto (fun n : ℕ ↦ n / M) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b * M, fun n hn ↦ ?_⟩
  exact (Nat.le_div_iff_mul_le hM).mpr hn

/-- Ergodic path-dependent dynamical decoupling (Sec. 3.4, `main.tex:435–443`, Eqs. `(59)–(60)`):
if `(Ω, μ)` is a probability space with measure-preserving `T` and ergodic `|G|`-step cycle map
`T^[|G|]`, and `A ω = ∑ r, c r ω • S r` has uniformly bounded measurable coefficients whose
expected operator has zero `G`-average, then for `μ`-a.e. `ω` and every `τ : ℂ`, the
`N`-cycle interleaved product converges to `1` as `N → ∞`. -/
theorem ae_tendsto_orderedProd_ddCycleStep_ergodic
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT_mp : MeasurePreserving T μ μ)
    (hT_erg : Ergodic (T^[Fintype.card G]) μ)
    (ρ : G → (H ≃ₗᵢ[ℂ] H)) (e : Fin (Fintype.card G) ≃ G)
    {d : ℕ} (c : Fin d → Ω → ℂ) (hc_meas : ∀ r, Measurable (c r))
    {C : ℝ} (hc_bound : ∀ r ω, ‖c r ω‖ ≤ C) (S : Fin d → (H →L[ℂ] H))
    (havg : groupAverageOp ρ (∑ r : Fin d, (∫ y, c r y ∂μ) • S r) = 0) :
    ∀ᵐ ω ∂μ, ∀ τ : ℂ,
      Tendsto (fun N : ℕ ↦ orderedProd (N * Fintype.card G)
        (fun k ↦ ddCycleStep ρ e (∑ r : Fin d, (c r ((T^[k]) ω)) • S r)
          (τ / ((N * Fintype.card G : ℕ) : ℂ))
          ⟨k % Fintype.card G, Nat.mod_lt k Fintype.card_pos⟩))
        atTop (𝓝 1) := by
  let M : ℕ := Fintype.card G
  have hM_pos : 0 < M := Fintype.card_pos
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  have hc_bound' : ∀ r ω, ‖c r ω‖ ≤ C' := fun r ω ↦ (hc_bound r ω).trans (le_max_left C 0)
  have h_ae_pair : ∀ᵐ ω ∂μ, ∀ (j : Fin M) (r : Fin d),
      Tendsto (fun Q : ℕ ↦ ((Q : ℂ)⁻¹) • ∑ q ∈ Finset.range Q, c r ((T^[q * M + j.val]) ω))
        atTop (𝓝 (∫ y, c r y ∂μ)) := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro r
    have hae0 := ae_tendsto_complex_birkhoffAverage μ hT_erg (hc_meas r) (fun ω ↦ hc_bound' r ω)
    have hae_j := ((hT_mp.iterate j.val).quasiMeasurePreserving).ae hae0
    filter_upwards [hae_j] with ω hω
    refine hω.congr fun Q ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, mul_comm q M]
  filter_upwards [h_ae_pair] with ω hω
  intro τ
  let A : Ω → H →L[ℂ] H := fun ω' ↦ ∑ r : Fin d, (c r ω') • S r
  let B_A : ℝ := ∑ r : Fin d, C' * ‖S r‖
  have hA_bound : ∀ ω' : Ω, ‖A ω'‖ ≤ B_A := fun ω' ↦ by
    calc
      ‖A ω'‖ ≤ ∑ r : Fin d, ‖(c r ω') • S r‖ := norm_sum_le _ _
      _ = ∑ r : Fin d, ‖c r ω'‖ * ‖S r‖ := by simp [norm_smul]
      _ ≤ ∑ r : Fin d, C' * ‖S r‖ :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hc_bound' r ω') (norm_nonneg _)
  let X : ℕ → H →L[ℂ] H := fun k ↦
    equivToCLM (ρ (e ⟨k % M, Nat.mod_lt k hM_pos⟩)).symm * A ((T^[k]) ω) *
      equivToCLM (ρ (e ⟨k % M, Nat.mod_lt k hM_pos⟩))
  have hX_bound : ∀ k, ‖X k‖ ≤ B_A := fun k ↦
    (norm_equivToCLM_conj_le _ _).trans (hA_bound _)
  have hX_cesaro :
      Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹) • ∑ k ∈ Finset.range n, X k) atTop (𝓝 0) := by
    have hblock_j : ∀ j : Fin M,
        Tendsto (fun Q : ℕ ↦ ((Q : ℂ)⁻¹) • ∑ q ∈ Finset.range Q, X (q * M + j.val))
          atTop (𝓝 (equivToCLM (ρ (e j)).symm *
            (∑ r : Fin d, (∫ y, c r y ∂μ) • S r) * equivToCLM (ρ (e j)))) := by
      intro j
      have heq_j : ∀ Q : ℕ, ((Q : ℂ)⁻¹) • ∑ q ∈ Finset.range Q, X (q * M + j.val) =
          ∑ r : Fin d,
            ((((Q : ℂ)⁻¹) • ∑ q ∈ Finset.range Q, c r ((T^[q * M + j.val]) ω)) •
              (equivToCLM (ρ (e j)).symm * S r * equivToCLM (ρ (e j)))) := fun Q ↦ by
        have hX_term : ∀ q : ℕ, X (q * M + j.val) =
            ∑ r : Fin d, c r ((T^[q * M + j.val]) ω) •
              (equivToCLM (ρ (e j)).symm * S r * equivToCLM (ρ (e j))) := fun q ↦ by
          have hj_mod : (⟨(q * M + j.val) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = j := by
            refine Fin.ext ?_
            dsimp only
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]
          dsimp only [X, A]
          rw [hj_mod, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_smul_comm, smul_mul_assoc]
        simp_rw [hX_term]
        rw [Finset.sum_comm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_smul, smul_smul, smul_eq_mul]
      simp_rw [heq_j]
      have hlim_sum : Tendsto (fun Q : ℕ ↦ ∑ r : Fin d,
          ((((Q : ℂ)⁻¹) • ∑ q ∈ Finset.range Q, c r ((T^[q * M + j.val]) ω)) •
            (equivToCLM (ρ (e j)).symm * S r * equivToCLM (ρ (e j)))))
          atTop (𝓝 (∑ r : Fin d, (∫ y, c r y ∂μ) •
            (equivToCLM (ρ (e j)).symm * S r * equivToCLM (ρ (e j))))) :=
        tendsto_finsetSum Finset.univ fun r _ ↦ (hω j r).smul_const _
      have hlim_eq : ∑ r : Fin d, (∫ y, c r y ∂μ) •
            (equivToCLM (ρ (e j)).symm * S r * equivToCLM (ρ (e j))) =
          equivToCLM (ρ (e j)).symm * (∑ r : Fin d, (∫ y, c r y ∂μ) • S r) *
            equivToCLM (ρ (e j)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc]
      rwa [hlim_eq] at hlim_sum
    have hmain : Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹) • ∑ k ∈ Finset.range ((n / M) * M), X k)
        atTop (𝓝 0) := by
      have hsum_split : ∀ Q : ℕ, ∑ k ∈ Finset.range (Q * M), X k =
          ∑ j : Fin M, ∑ q ∈ Finset.range Q, X (q * M + j.val) := fun Q ↦ by
        rw [← Fin.sum_univ_eq_sum_range]
        calc
          ∑ k : Fin (Q * M), X k.val
              = ∑ p : Fin Q × Fin M, X (finProdFinEquiv p).val :=
                (Equiv.sum_comp finProdFinEquiv fun k : Fin (Q * M) ↦ X k.val).symm
          _ = ∑ p : Fin Q × Fin M, X (p.1.val * M + p.2.val) := by
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
          _ = ∑ j : Fin M, ∑ q : Fin Q, X (q.val * M + j.val) := by
                rw [Fintype.sum_prod_type, Finset.sum_comm]
          _ = ∑ j : Fin M, ∑ q ∈ Finset.range Q, X (q * M + j.val) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                exact Fin.sum_univ_eq_sum_range (fun q ↦ X (q * M + j.val)) Q
      have heq_main : ∀ n : ℕ, 1 ≤ n → M ≤ n →
          ((n : ℂ)⁻¹) • ∑ k ∈ Finset.range ((n / M) * M), X k =
            ((((n / M : ℕ) : ℂ) * (M : ℂ)) / (n : ℂ)) •
              (((M : ℂ)⁻¹) • ∑ j : Fin M,
                (((n / M : ℕ) : ℂ)⁻¹) • ∑ q ∈ Finset.range (n / M), X (q * M + j.val)) := by
        intro n _ hMn
        have hQ_pos : 0 < n / M := Nat.div_pos hMn hM_pos
        have hQc : ((n / M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
        have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
        rw [hsum_split (n / M), ← Finset.smul_sum, smul_smul, smul_smul]
        congr 1
        field_simp [hQc, hMc]
      have hdiv_lim : Tendsto (fun n : ℕ ↦ ((((n / M : ℕ) : ℂ) * (M : ℂ)) / (n : ℂ)))
          atTop (𝓝 1) := tendsto_div_mul_div_self_atTop M hM_pos
      have havg_lim : Tendsto (fun n : ℕ ↦
          ((M : ℂ)⁻¹) • ∑ j : Fin M,
            (((n / M : ℕ) : ℂ)⁻¹) • ∑ q ∈ Finset.range (n / M), X (q * M + j.val))
          atTop (𝓝 (groupAverageOp ρ (∑ r : Fin d, (∫ y, c r y ∂μ) • S r))) := by
        have hQ_lim := tendsto_nat_div_const_atTop M hM_pos
        have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ j : Fin M,
            (((n / M : ℕ) : ℂ)⁻¹) • ∑ q ∈ Finset.range (n / M), X (q * M + j.val))
            atTop (𝓝 (∑ j : Fin M, equivToCLM (ρ (e j)).symm *
              (∑ r : Fin d, (∫ y, c r y ∂μ) • S r) * equivToCLM (ρ (e j)))) :=
          tendsto_finsetSum Finset.univ fun j _ ↦ (hblock_j j).comp hQ_lim
        have htot := hsum_lim.const_smul ((M : ℂ)⁻¹)
        rwa [← groupAverageOp_eq_fin_sum ρ e (∑ r : Fin d, (∫ y, c r y ∂μ) • S r)] at htot
      rw [havg] at havg_lim
      have hprod := hdiv_lim.smul havg_lim
      rw [one_smul] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop (max 1 M)] with n hn
      exact (heq_main n (le_trans (le_max_left 1 M) hn) (le_trans (le_max_right 1 M) hn)).symm
    have hrem : Tendsto (fun n : ℕ ↦
        ((n : ℂ)⁻¹) • ∑ k ∈ Finset.Ico ((n / M) * M) n, X k) atTop (𝓝 0) := by
      have hrem_bound : ∀ n : ℕ, 1 ≤ n →
          ‖((n : ℂ)⁻¹) • ∑ k ∈ Finset.Ico ((n / M) * M) n, X k‖ ≤
            (M : ℝ) * B_A * (n : ℝ)⁻¹ := fun n hn1 ↦ by
        have hsub : n - (n / M) * M < M := by
          have h := Nat.div_add_mod n M
          have hlt := Nat.mod_lt n hM_pos
          rw [mul_comm M (n / M)] at h
          omega
        have hB_nn : 0 ≤ B_A := Finset.sum_nonneg fun r _ ↦ mul_nonneg hC'_nn (norm_nonneg _)
        rw [norm_smul, norm_inv, Complex.norm_natCast]
        calc
          (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.Ico ((n / M) * M) n, X k‖
              ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico ((n / M) * M) n, ‖X k‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.Ico ((n / M) * M) n, B_A :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun k _ ↦ hX_bound k) (by positivity)
          _ = (n : ℝ)⁻¹ * (((n - (n / M) * M : ℕ) : ℝ) * B_A) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ (n : ℝ)⁻¹ * ((M : ℝ) * B_A) := by
                have hle_r : ((n - (n / M) * M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hsub.le
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hle_r hB_nn) (by positivity)
          _ = (M : ℝ) * B_A * (n : ℝ)⁻¹ := by ring
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using tendsto_inv_atTop_nhds_zero_nat.const_mul ((M : ℝ) * B_A))
      filter_upwards [eventually_ge_atTop 1] with n hn1
      simpa using hrem_bound n hn1
    have hsum_total : ∀ n : ℕ, ((n : ℂ)⁻¹) • ∑ k ∈ Finset.range n, X k =
        ((n : ℂ)⁻¹) • ∑ k ∈ Finset.range ((n / M) * M), X k +
          ((n : ℂ)⁻¹) • ∑ k ∈ Finset.Ico ((n / M) * M) n, X k := fun n ↦ by
      rw [← smul_add, ← Finset.sum_range_add_sum_Ico X (Nat.div_mul_le_self n M)]
    simp_rw [hsum_total]
    simpa using hmain.add hrem
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have htend_full := tendsto_orderedProd_exp_of_cesaro_zero_of_norm_one_le h1 B_A X hX_bound
    hX_cesaro τ
  have hmul_top : Tendsto (fun N : ℕ ↦ N * M) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun N hN ↦ le_trans hN (Nat.le_mul_of_pos_right N hM_pos)⟩
  have hsub := htend_full.comp hmul_top
  refine hsub.congr fun N ↦ ?_
  refine orderedProd_congr fun k _ ↦ ?_
  dsimp only [X]
  exact (ddCycleStep_eq_exp_conj ρ e (∑ r : Fin d, (c r ((T^[k]) ω)) • S r)
    (τ / ((N * M : ℕ) : ℂ)) ⟨k % M, Nat.mod_lt k hM_pos⟩).symm

/-- Trace-class CPTP superoperator convergence for anti-Hermitian ergodic path-dependent
dynamical decoupling (Sec. 3.4, `main.tex:435–443`, Eqs. `(59)–(60)`). -/
theorem ae_tendsto_unitaryConjCLM_orderedProd_ddCycleStep_ergodic
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT_mp : MeasurePreserving T μ μ)
    (hT_erg : Ergodic (T^[Fintype.card G]) μ)
    (ρ : G → (H ≃ₗᵢ[ℂ] H)) (e : Fin (Fintype.card G) ≃ G)
    {d : ℕ} (c : Fin d → Ω → ℂ) (hc_meas : ∀ r, Measurable (c r))
    {C : ℝ} (hc_bound : ∀ r ω, ‖c r ω‖ ≤ C) (S : Fin d → (H →L[ℂ] H))
    (hanti : ∀ ω, ContinuousLinearMap.adjoint (∑ r : Fin d, (c r ω) • S r) =
      -(∑ r : Fin d, (c r ω) • S r))
    (havg : groupAverageOp ρ (∑ r : Fin d, (∫ y, c r y ∂μ) • S r) = 0) :
    ∀ᵐ ω ∂μ, ∀ (τ : ℝ) (σ : TraceClassEnd H),
      Tendsto (fun N : ℕ ↦
        TauCeti.unitaryConjCLM (orderedProd (N * Fintype.card G)
          (fun k ↦ ddCycleStep ρ e (∑ r : Fin d, (c r ((T^[k]) ω)) • S r)
            ((τ / ((N * Fintype.card G : ℕ) : ℝ) : ℝ) : ℂ)
            ⟨k % Fintype.card G, Nat.mod_lt k Fintype.card_pos⟩)) σ)
        atTop (𝓝 σ) := by
  filter_upwards [ae_tendsto_orderedProd_ddCycleStep_ergodic μ hT_mp hT_erg ρ e c hc_meas
    hc_bound S havg] with ω hω
  intro τ σ
  have htend_op := hω (τ : ℂ)
  have hcast : ∀ N : ℕ, ((τ / ((N * Fintype.card G : ℕ) : ℝ) : ℝ) : ℂ) =
      (τ : ℂ) / ((N * Fintype.card G : ℕ) : ℂ) := fun N ↦ by push_cast; rfl
  have hid :
      TauCeti.unitaryConjCLM (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ (TraceClassEnd H) := by
    rw [TauCeti.unitaryConjCLM_def, ← ContinuousLinearMap.star_eq_adjoint, star_one,
      TauCeti.sandwichCLM_one_one]
  have hchannel : Tendsto (fun N : ℕ ↦
      TauCeti.unitaryConjCLM (orderedProd (N * Fintype.card G)
        (fun k ↦ ddCycleStep ρ e (∑ r : Fin d, (c r ((T^[k]) ω)) • S r)
          ((τ / ((N * Fintype.card G : ℕ) : ℝ) : ℝ) : ℂ)
          ⟨k % Fintype.card G, Nat.mod_lt k Fintype.card_pos⟩)))
      atTop (𝓝 (ContinuousLinearMap.id ℂ (TraceClassEnd H))) := by
    rw [← hid, tendsto_iff_norm_sub_tendsto_zero]
    have hnorm0 : Tendsto (fun N : ℕ ↦ 2 * ‖orderedProd (N * Fintype.card G)
        (fun k ↦ ddCycleStep ρ e (∑ r : Fin d, (c r ((T^[k]) ω)) • S r)
          ((τ / ((N * Fintype.card G : ℕ) : ℝ) : ℝ) : ℂ)
          ⟨k % Fintype.card G, Nat.mod_lt k Fintype.card_pos⟩) - 1‖) atTop (𝓝 0) := by
      have ht := (tendsto_iff_norm_sub_tendsto_zero.mp htend_op).const_mul 2
      simpa only [mul_zero, ← hcast] using ht
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hnorm0
    have hU_mem : orderedProd (N * Fintype.card G)
        (fun k ↦ ddCycleStep ρ e (∑ r : Fin d, (c r ((T^[k]) ω)) • S r)
          ((τ / ((N * Fintype.card G : ℕ) : ℝ) : ℝ) : ℂ)
          ⟨k % Fintype.card G, Nat.mod_lt k Fintype.card_pos⟩) ∈ unitary (H →L[ℂ] H) :=
      orderedProd_mem_unitary _ _ fun k _ ↦
        ddCycleStep_mem_unitary ρ e (hanti ((T^[k]) ω)) _ _
    exact TauCeti.norm_unitaryConjCLM_sub_le (norm_le_one_of_mem_unitary hU_mem)
      ContinuousLinearMap.norm_id_le
  have happly :=
    (ContinuousLinearMap.apply ℂ (TraceClassEnd H) σ).continuous.continuousAt.tendsto.comp hchannel
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.id_apply] using happly

end ErgodicDD

end Papers.arxiv_2307_02059
