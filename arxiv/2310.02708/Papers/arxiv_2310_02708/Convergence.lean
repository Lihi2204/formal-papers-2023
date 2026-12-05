module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Shanpu Shen, Matteo Nerini,
   Marco Di Renzo, Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Mutual Coupling: Modeling and Optimization", arXiv:2310.02708 (v1),
   https://arxiv.org/abs/2310.02708v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02708.PassiveBounds

/-!
# Sharp Convergence Repairs for Section III.C.3

Formalizes the sharp monotonicity and convergence repairs for Section III.C.3 (`Convergence`,
`FINAL_VERSION.tex`, lines 381–391) of `arXiv:2310.02708v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_02708.surrogateGain_sub_le_neumannErr`: approximate monotonicity showing
  any one-step surrogate drop `C^l - C^{l+1}` is bounded by `neumannStepError = O(δ^2)`.
- `Papers.arxiv_2310_02708.surrogateGain_algo_sub_le_neumannErr`: literal Algorithm S1–S6
  (`bdRisAlgoZ`) formulation for `k + 1 → k + 2`.
- `Papers.arxiv_2310_02708.surrogateGain_mono_of_ascent_margin`: exact surrogate monotonicity
  `C^l ≤ C^{l+1}` when the next-step sine-squared surplus dominates `neumannStepError`.
- `Papers.arxiv_2310_02708.exists_delta_iterCoeffA_sq_gt`: strict single-step ascent of the
  true channel gain `‖a‖^2` for sufficiently small `δ > 0` at every non-stationary iterate.
- `Papers.arxiv_2310_02708.exists_adaptive_bdRisSeq_converges`: global monotone convergence of
  `‖a^l‖^2` and `surrogateGain` to a common finite limit under adaptive step sizes `δSeq l → 0`,
  taking strictly positive ascending steps at every non-stationary iterate.
- `Papers.arxiv_2310_02708.jointNonVacuity_convergence_witness`: joint non-vacuity witness
  satisfying strict passivity, nonzero mutual coupling, group BD-RIS initialization, and both
  non-stationary ascent hypotheses (`a^0 ≠ 0` and positive sine-squared sum).

## Source correspondence

- `FINAL_VERSION.tex` (`arXiv:2310.02708v1`): Section III.C.3 (`Convergence`, `lines 381–391`).

## Formalization Notes

- Repairs the Section III.C.3 fixed-`δ` monotonicity gap (`FINAL_VERSION.tex`, lines 389–390);
  see `README.md#formalization-notes` and `ConvergenceCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2310_02708

open Matrix
open scoped Matrix.Norms.Operator

/-! ### 1. Quantitative Repairs and Global Adaptive Convergence -/

section ConvergenceRepairs

/-- Repair 1 (Approximate one-step monotonicity): along `bdRisIterSeq`, any decrease
`C^l - C^{l+1}` is bounded by `neumannStepError`, i.e. at most `O(δ^2)`, whenever
`Mbar * δ * ‖(Z_II + Z_I^l)⁻¹‖ < 1`. -/
theorem surrogateGain_sub_le_neumannErr {G Mbar : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    {Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hII : IsStrictlyPassive Z_II) (hZ₀ : IsGroupBDRISImpedance Z_I0)
    (z_IT : Fin (G * Mbar) → ℂ) (l : ℕ)
    (hsmall : (Mbar : ℝ) * δ *
      ‖(Z_II + bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l)⁻¹‖ < 1) :
    surrogateGain G Mbar z_RT z_RI Z_II
        (bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l) z_IT δ -
      surrogateGain G Mbar z_RT z_RI Z_II
        (bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ (l + 1)) z_IT δ ≤
      neumannStepError Mbar δ
        ‖(Z_II + bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l)⁻¹‖ z_RT z_RI z_IT := by
  set Z_l := bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l
  set Z_next := bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ (l + 1)
  have hA : IsUnit (Z_II + Z_l) := isUnit_bdRisIterSeq z_RT z_RI hII hZ₀ z_IT δ l
  have hZ_next_eq :
      Z_next = bdRisUpdate Z_l (optOmegaMatrix G Mbar z_RT z_RI Z_II Z_l z_IT δ) :=
    bdRisIterSeq_succ _ _ _ _ _ _ _ _ _
  have happrox := surrogateGain_step_approx hδ z_RT z_RI hA z_IT hsmall
  dsimp only at happrox
  rw [← hZ_next_eq] at happrox
  have hCnext : ‖iterCoeffA z_RT z_RI Z_II Z_next z_IT‖ ^ 2 ≤
      surrogateGain G Mbar z_RT z_RI Z_II Z_next z_IT δ := by
    have h := norm_sq_iterCoeffA_le_surrogateGain z_RT z_RI Z_II Z_next z_IT hδ
    exact h.1.trans h.2
  have hsub :
      surrogateGain G Mbar z_RT z_RI Z_II Z_l z_IT δ -
        ‖iterCoeffA z_RT z_RI Z_II Z_next z_IT‖ ^ 2 ≤
      neumannStepError Mbar δ ‖(Z_II + Z_l)⁻¹‖ z_RT z_RI z_IT := by
    have habs :
        surrogateGain G Mbar z_RT z_RI Z_II Z_l z_IT δ -
          ‖iterCoeffA z_RT z_RI Z_II Z_next z_IT‖ ^ 2 ≤
        |‖iterCoeffA z_RT z_RI Z_II Z_next z_IT‖ ^ 2 -
          surrogateGain G Mbar z_RT z_RI Z_II Z_l z_IT δ| := by
      rw [← neg_sub]
      exact neg_le_abs _
    exact habs.trans happrox
  linarith

/-- Literal Algorithm S1–S6 (`bdRisAlgoZ`) formulation of `surrogateGain_sub_le_neumannErr`
for steps `k + 1` and `k + 2`. -/
theorem surrogateGain_algo_sub_le_neumannErr {G Mbar : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    {Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hII : IsStrictlyPassive Z_II) (hZ₀ : IsGroupBDRISImpedance Z_I0)
    (z_IT : Fin (G * Mbar) → ℂ) (k : ℕ)
    (hsmall : (Mbar : ℝ) * δ *
      ‖(Z_II + bdRisAlgoZ G Mbar z_RT z_RI Z_II Z_I0 z_IT δ (k + 1))⁻¹‖ < 1) :
    surrogateGain G Mbar z_RT z_RI Z_II
        (bdRisAlgoZ G Mbar z_RT z_RI Z_II Z_I0 z_IT δ (k + 1)) z_IT δ -
      surrogateGain G Mbar z_RT z_RI Z_II
        (bdRisAlgoZ G Mbar z_RT z_RI Z_II Z_I0 z_IT δ (k + 2)) z_IT δ ≤
      neumannStepError Mbar δ
        ‖(Z_II + bdRisAlgoZ G Mbar z_RT z_RI Z_II Z_I0 z_IT δ (k + 1))⁻¹‖ z_RT z_RI z_IT := by
  simp only [bdRisAlgoZ_succ_eq_bdRisIterSeq] at hsmall ⊢
  exact surrogateGain_sub_le_neumannErr hδ z_RT z_RI hII hZ₀ z_IT k hsmall

/-- Repair 2 (Conditional exact one-step monotonicity): whenever `Mbar * δ * ‖(Z_II + Z_I^l)⁻¹‖ < 1`
and the Step-`(l+1)` surplus `surrogateGain (Z_I^{l+1}) - ‖a(Z_I^{l+1})‖^2` dominates the
Step-`l` Neumann error, `C^{l+1} ≥ C^l` holds rigorously. -/
theorem surrogateGain_mono_of_ascent_margin {G Mbar : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    {Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hII : IsStrictlyPassive Z_II) (hZ₀ : IsGroupBDRISImpedance Z_I0)
    (z_IT : Fin (G * Mbar) → ℂ) (l : ℕ)
    (hsmall : (Mbar : ℝ) * δ *
      ‖(Z_II + bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l)⁻¹‖ < 1)
    (hmargin :
      neumannStepError Mbar δ
        ‖(Z_II + bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l)⁻¹‖ z_RT z_RI z_IT ≤
      surrogateGain G Mbar z_RT z_RI Z_II
          (bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ (l + 1)) z_IT δ -
        ‖iterCoeffA z_RT z_RI Z_II
          (bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ (l + 1)) z_IT‖ ^ 2) :
    surrogateGain G Mbar z_RT z_RI Z_II
        (bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l) z_IT δ ≤
      surrogateGain G Mbar z_RT z_RI Z_II
        (bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ (l + 1)) z_IT δ := by
  set Z_l := bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l
  set Z_next := bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ (l + 1)
  have hA : IsUnit (Z_II + Z_l) := isUnit_bdRisIterSeq z_RT z_RI hII hZ₀ z_IT δ l
  have hZ_next_eq :
      Z_next = bdRisUpdate Z_l (optOmegaMatrix G Mbar z_RT z_RI Z_II Z_l z_IT δ) :=
    bdRisIterSeq_succ _ _ _ _ _ _ _ _ _
  have happrox := surrogateGain_step_approx hδ z_RT z_RI hA z_IT hsmall
  dsimp only at happrox
  rw [← hZ_next_eq] at happrox
  have hsub :
      surrogateGain G Mbar z_RT z_RI Z_II Z_l z_IT δ -
        ‖iterCoeffA z_RT z_RI Z_II Z_next z_IT‖ ^ 2 ≤
      neumannStepError Mbar δ ‖(Z_II + Z_l)⁻¹‖ z_RT z_RI z_IT := by
    have habs :
        surrogateGain G Mbar z_RT z_RI Z_II Z_l z_IT δ -
          ‖iterCoeffA z_RT z_RI Z_II Z_next z_IT‖ ^ 2 ≤
        |‖iterCoeffA z_RT z_RI Z_II Z_next z_IT‖ ^ 2 -
          surrogateGain G Mbar z_RT z_RI Z_II Z_l z_IT δ| := by
      rw [← neg_sub]
      exact neg_le_abs _
    exact habs.trans happrox
  linarith

/-- Repair 3 (Small-step strict ascent of the true channel gain): at any non-stationary BD-RIS
impedance `Z_I` where `a ≠ 0` and `∑ g i, ‖(e_g P)_i‖ sin² θ_{g,i} > 0`, there exists `δ₀ > 0`
such that for all `δ ∈ Set.Ioc 0 δ₀`, one update step strictly increases `|a|^2`. -/
theorem exists_delta_iterCoeffA_sq_gt {G Mbar : ℕ} (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    {Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hA : IsUnit (Z_II + Z_I)) (z_IT : Fin (G * Mbar) → ℂ)
    (ha_ne : iterCoeffA z_RT z_RI Z_II Z_I z_IT ≠ 0)
    (hS_pos : 0 < ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
      ‖iterEP z_RI Z_II Z_I z_IT g i‖ *
        Real.sin (Complex.arg (iterCoeffA z_RT z_RI Z_II Z_I z_IT) -
          Complex.arg (iterEP z_RI Z_II Z_I z_IT g i)) ^ 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      (Mbar : ℝ) * δ * ‖(Z_II + Z_I)⁻¹‖ < 1 ∧
        ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT‖ ^ 2 <
          ‖iterCoeffA z_RT z_RI Z_II
            (bdRisUpdate Z_I (optOmegaMatrix G Mbar z_RT z_RI Z_II Z_I z_IT δ)) z_IT‖ ^ 2 := by
  set a := iterCoeffA z_RT z_RI Z_II Z_I z_IT
  set eP := iterEP z_RI Z_II Z_I z_IT
  set S : ℝ := ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
    ‖eP g i‖ * Real.sin (Complex.arg a - Complex.arg (eP g i)) ^ 2
  set invN : ℝ := ‖(Z_II + Z_I)⁻¹‖
  have hinvN0 : 0 ≤ invN := norm_nonneg _
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  set δ₁ : ℝ :=
    if (Mbar : ℝ) * invN = 0 then 1 else 1 / (2 * ((Mbar : ℝ) * invN))
  have hδ₁_pos : 0 < δ₁ := by
    dsimp only [δ₁]
    split_ifs with h0
    · exact zero_lt_one
    · have hpos : 0 < (Mbar : ℝ) * invN :=
        lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg Mbar) hinvN0) (Ne.symm h0)
      positivity
  set K : ℝ :=
    ((∑ i, ‖z_RI i‖) * ((Mbar : ℝ) ^ 2 * invN ^ 3 * 2) * ‖z_IT‖) *
      (2 * (‖z_RT‖ + (∑ i, ‖z_RI i‖) * (invN * 2) * ‖z_IT‖))
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  set δ₀ : ℝ := min δ₁ (‖a‖ * S / (K + 1))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos (by positivity)
  refine ⟨δ₀, hδ₀_pos, fun δ hδ_pos hδ_le ↦ ?_⟩
  have hδ_le₁ : δ ≤ δ₁ := hδ_le.trans (min_le_left _ _)
  have hδ_le₂ : δ ≤ ‖a‖ * S / (K + 1) := hδ_le.trans (min_le_right _ _)
  have hsmall_half : (Mbar : ℝ) * δ * invN ≤ 1 / 2 := by
    dsimp only [δ₁] at hδ_le₁
    split_ifs at hδ_le₁ with h0
    · rw [mul_right_comm, h0, zero_mul]; norm_num
    · have hpos : 0 < (Mbar : ℝ) * invN :=
        lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg Mbar) hinvN0) (Ne.symm h0)
      calc
        (Mbar : ℝ) * δ * invN = ((Mbar : ℝ) * invN) * δ := by ring
        _ ≤ ((Mbar : ℝ) * invN) * (1 / (2 * ((Mbar : ℝ) * invN))) := by gcongr
        _ = 1 / 2 := by field_simp; exact div_self hpos.ne'
  have hsmall : (Mbar : ℝ) * δ * invN < 1 := hsmall_half.trans_lt (by norm_num)
  refine ⟨hsmall, ?_⟩
  have happrox := surrogateGain_step_approx hδ_pos.le z_RT z_RI hA z_IT hsmall
  dsimp only at happrox
  have hdenom : 1 / 2 ≤ 1 - (Mbar : ℝ) * δ * invN := by linarith
  have herr_le : neumannStepError Mbar δ invN z_RT z_RI z_IT ≤ K * δ ^ 2 := by
    rw [neumannStepError_def]
    have hinv1 : (1 - (Mbar : ℝ) * δ * invN)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) zero_lt_two]
      exact hdenom.trans_eq' (by norm_num)
    have h1 :
        ((Mbar : ℝ) * δ) ^ 2 * invN ^ 3 / (1 - (Mbar : ℝ) * δ * invN) ≤
          ((Mbar : ℝ) ^ 2 * invN ^ 3 * 2) * δ ^ 2 := by
      rw [div_eq_mul_inv, mul_pow]
      calc
        (Mbar : ℝ) ^ 2 * δ ^ 2 * invN ^ 3 * (1 - (Mbar : ℝ) * δ * invN)⁻¹
          ≤ (Mbar : ℝ) ^ 2 * δ ^ 2 * invN ^ 3 * 2 := by gcongr
        _ = ((Mbar : ℝ) ^ 2 * invN ^ 3 * 2) * δ ^ 2 := by ring
    have h2 :
        invN / (1 - (Mbar : ℝ) * δ * invN) ≤ invN * 2 := by
      rw [div_eq_mul_inv]
      gcongr
    have hprod :
        ((∑ i, ‖z_RI i‖) * (((Mbar : ℝ) * δ) ^ 2 * invN ^ 3 /
            (1 - (Mbar : ℝ) * δ * invN)) * ‖z_IT‖) *
          (2 * (‖z_RT‖ + (∑ i, ‖z_RI i‖) *
            (invN / (1 - (Mbar : ℝ) * δ * invN)) * ‖z_IT‖)) ≤
          ((∑ i, ‖z_RI i‖) * (((Mbar : ℝ) ^ 2 * invN ^ 3 * 2) * δ ^ 2) * ‖z_IT‖) *
            (2 * (‖z_RT‖ + (∑ i, ‖z_RI i‖) * (invN * 2) * ‖z_IT‖)) := by
      gcongr
    refine hprod.trans_eq ?_
    dsimp only [K]
    ring
  have hlower := norm_sq_iterCoeffA_le_surrogateGain z_RT z_RI Z_II Z_I z_IT hδ_pos.le
  have hsurr : ‖a‖ ^ 2 + 2 * ‖a‖ * S * δ ≤ surrogateGain G Mbar z_RT z_RI Z_II Z_I z_IT δ := by
    have hsq : ‖a‖ ^ 2 + 2 * ‖a‖ * S * δ ≤ (‖a‖ + δ * S) ^ 2 := by
      have hdiff : (‖a‖ + δ * S) ^ 2 - (‖a‖ ^ 2 + 2 * ‖a‖ * S * δ) = (δ * S) ^ 2 := by ring
      linarith [sq_nonneg (δ * S)]
    exact hsq.trans hlower.2
  have hstep_sub :
      surrogateGain G Mbar z_RT z_RI Z_II Z_I z_IT δ -
        ‖iterCoeffA z_RT z_RI Z_II
          (bdRisUpdate Z_I (optOmegaMatrix G Mbar z_RT z_RI Z_II Z_I z_IT δ)) z_IT‖ ^ 2 ≤
      K * δ ^ 2 := by
    have habs :
        surrogateGain G Mbar z_RT z_RI Z_II Z_I z_IT δ -
          ‖iterCoeffA z_RT z_RI Z_II
            (bdRisUpdate Z_I (optOmegaMatrix G Mbar z_RT z_RI Z_II Z_I z_IT δ)) z_IT‖ ^ 2 ≤
        |‖iterCoeffA z_RT z_RI Z_II
            (bdRisUpdate Z_I (optOmegaMatrix G Mbar z_RT z_RI Z_II Z_I z_IT δ)) z_IT‖ ^ 2 -
          surrogateGain G Mbar z_RT z_RI Z_II Z_I z_IT δ| := by
      rw [← neg_sub]
      exact neg_le_abs _
    exact (habs.trans happrox).trans herr_le
  have hKδ : K * δ < 2 * ‖a‖ * S := by
    have hK_lt : K * (‖a‖ * S / (K + 1)) < ‖a‖ * S := by
      have hnum : K < K + 1 := lt_add_one K
      have hpos_prod : 0 < ‖a‖ * S := mul_pos ha_pos hS_pos
      calc
        K * (‖a‖ * S / (K + 1)) = (K / (K + 1)) * (‖a‖ * S) := by ring
        _ < 1 * (‖a‖ * S) := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr hnum) hpos_prod
        _ = ‖a‖ * S := one_mul _
    have h1 : K * δ ≤ K * (‖a‖ * S / (K + 1)) := mul_le_mul_of_nonneg_left hδ_le₂ hK0
    linarith [mul_pos ha_pos hS_pos]
  nlinarith [sq_nonneg δ]

/-- Repair 4 (Global monotone convergence under adaptive step sizes): under `IsStrictlyPassive Z_II`
and `IsGroupBDRISImpedance Z_I0`, there exists an adaptive step-size sequence `δSeq ≥ 0` with
`δSeq l → 0` such that the resulting `bdRisUpdate` trajectory preserves `IsGroupBDRISImpedance`,
takes strictly positive ascending steps at every non-stationary iterate (`a^l ≠ 0`, `S^l > 0`),
makes the true channel gain `‖a^l‖^2` monotonically non-decreasing, and converges (together with
`surrogateGain`) to a finite limit `L`. -/
theorem exists_adaptive_bdRisSeq_converges {G Mbar : ℕ} (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    {Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hII : IsStrictlyPassive Z_II) (hZ₀ : IsGroupBDRISImpedance Z_I0)
    (z_IT : Fin (G * Mbar) → ℂ) :
    ∃ (δSeq : ℕ → ℝ) (ZSeq : ℕ → Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ),
      ZSeq 0 = Z_I0 ∧
      (∀ l, 0 ≤ δSeq l) ∧
      (∀ l, ZSeq (l + 1) = bdRisUpdate (ZSeq l)
        (optOmegaMatrix G Mbar z_RT z_RI Z_II (ZSeq l) z_IT (δSeq l))) ∧
      (∀ l, IsGroupBDRISImpedance (ZSeq l)) ∧
      (∀ l, iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT ≠ 0 →
        0 < (∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
          ‖iterEP z_RI Z_II (ZSeq l) z_IT g i‖ *
            Real.sin (Complex.arg (iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT) -
              Complex.arg (iterEP z_RI Z_II (ZSeq l) z_IT g i)) ^ 2) →
        0 < δSeq l ∧
          ‖iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT‖ ^ 2 <
            ‖iterCoeffA z_RT z_RI Z_II (ZSeq (l + 1)) z_IT‖ ^ 2) ∧
      Monotone (fun l ↦ ‖iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT‖ ^ 2) ∧
      Filter.Tendsto δSeq Filter.atTop (nhds 0) ∧
      ∃ L : ℝ,
        Filter.Tendsto (fun l ↦ ‖iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT‖ ^ 2)
          Filter.atTop (nhds L) ∧
        Filter.Tendsto (fun l ↦ surrogateGain G Mbar z_RT z_RI Z_II (ZSeq l) z_IT (δSeq l))
          Filter.atTop (nhds L) := by
  classical
  let stepFn : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ → ℕ →
      Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ × ℝ := fun Z l ↦
    if hI : IsGroupBDRISImpedance Z ∧ iterCoeffA z_RT z_RI Z_II Z z_IT ≠ 0 ∧
        0 < ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
          ‖iterEP z_RI Z_II Z z_IT g i‖ *
            Real.sin (Complex.arg (iterCoeffA z_RT z_RI Z_II Z z_IT) -
              Complex.arg (iterEP z_RI Z_II Z z_IT g i)) ^ 2 then
      let δ₀ := Classical.choose (exists_delta_iterCoeffA_sq_gt z_RT z_RI
        (isUnit_add_of_isStrictlyPassive_of_isGroupBDRIS hII hI.1) z_IT hI.2.1 hI.2.2)
      let δ := min δ₀ (1 / ((l : ℝ) + 1))
      (bdRisUpdate Z (optOmegaMatrix G Mbar z_RT z_RI Z_II Z z_IT δ), δ)
    else
      (bdRisUpdate Z (optOmegaMatrix G Mbar z_RT z_RI Z_II Z z_IT 0), 0)
  let ZSeq : ℕ → Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ :=
    Nat.rec Z_I0 (fun l Z_cur ↦ (stepFn Z_cur l).1)
  let δSeq : ℕ → ℝ := fun l ↦ (stepFn (ZSeq l) l).2
  have hZ_rec : ∀ l, ZSeq (l + 1) =
      bdRisUpdate (ZSeq l) (optOmegaMatrix G Mbar z_RT z_RI Z_II (ZSeq l) z_IT (δSeq l)) := by
    intro l
    change (stepFn (ZSeq l) l).1 = _
    dsimp only [stepFn, δSeq]
    split_ifs <;> rfl
  have hδ_nonneg : ∀ l, 0 ≤ δSeq l := by
    intro l
    change 0 ≤ (stepFn (ZSeq l) l).2
    dsimp only [stepFn]
    split_ifs with hI
    · have hδ₀ := (Classical.choose_spec (exists_delta_iterCoeffA_sq_gt z_RT z_RI
        (isUnit_add_of_isStrictlyPassive_of_isGroupBDRIS hII hI.1) z_IT hI.2.1 hI.2.2)).1
      exact le_min hδ₀.le (by positivity)
    · exact le_rfl
  have hδ_le_inv : ∀ l, δSeq l ≤ 1 / ((l : ℝ) + 1) := by
    intro l
    change (stepFn (ZSeq l) l).2 ≤ 1 / ((l : ℝ) + 1)
    dsimp only [stepFn]
    split_ifs
    · exact min_le_right _ _
    · positivity
  have hGroup : ∀ l, IsGroupBDRISImpedance (ZSeq l) := by
    intro l
    induction l with
    | zero => exact hZ₀
    | succ l ih =>
      rw [hZ_rec l]
      exact isGroupBDRISImpedance_bdRisUpdate ih
        (isGroupSymmetricBlock_optOmegaMatrix G Mbar z_RT z_RI Z_II (ZSeq l) z_IT (δSeq l))
  have hstrict : ∀ l, iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT ≠ 0 →
      0 < (∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
        ‖iterEP z_RI Z_II (ZSeq l) z_IT g i‖ *
          Real.sin (Complex.arg (iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT) -
            Complex.arg (iterEP z_RI Z_II (ZSeq l) z_IT g i)) ^ 2) →
      0 < δSeq l ∧
        ‖iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT‖ ^ 2 <
          ‖iterCoeffA z_RT z_RI Z_II (ZSeq (l + 1)) z_IT‖ ^ 2 := by
    intro l ha hS
    have hcond :
        IsGroupBDRISImpedance (ZSeq l) ∧ iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT ≠ 0 ∧
          0 < ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
            ‖iterEP z_RI Z_II (ZSeq l) z_IT g i‖ *
              Real.sin (Complex.arg (iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT) -
                Complex.arg (iterEP z_RI Z_II (ZSeq l) z_IT g i)) ^ 2 :=
      ⟨hGroup l, ha, hS⟩
    have hδ_eq :
        δSeq l = min (Classical.choose (exists_delta_iterCoeffA_sq_gt z_RT z_RI
          (isUnit_add_of_isStrictlyPassive_of_isGroupBDRIS hII hcond.1) z_IT hcond.2.1 hcond.2.2))
          (1 / ((l : ℝ) + 1)) := by
      change (stepFn (ZSeq l) l).2 = _
      dsimp only [stepFn]
      split_ifs
      rfl
    have hspec := Classical.choose_spec (exists_delta_iterCoeffA_sq_gt z_RT z_RI
      (isUnit_add_of_isStrictlyPassive_of_isGroupBDRIS hII hcond.1) z_IT hcond.2.1 hcond.2.2)
    have hδ_pos : 0 < δSeq l := by
      rw [hδ_eq]
      exact lt_min hspec.1 (by positivity)
    refine ⟨hδ_pos, ?_⟩
    rw [hZ_rec l]
    exact (hspec.2 (δSeq l) hδ_pos (hδ_eq ▸ min_le_left _ _)).2
  have hstep_mono : ∀ l,
      ‖iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT‖ ^ 2 ≤
        ‖iterCoeffA z_RT z_RI Z_II (ZSeq (l + 1)) z_IT‖ ^ 2 := by
    intro l
    by_cases hcond :
        iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT ≠ 0 ∧
          0 < ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
            ‖iterEP z_RI Z_II (ZSeq l) z_IT g i‖ *
              Real.sin (Complex.arg (iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT) -
                Complex.arg (iterEP z_RI Z_II (ZSeq l) z_IT g i)) ^ 2
    · exact (hstrict l hcond.1 hcond.2).2.le
    · have hnot : ¬ (IsGroupBDRISImpedance (ZSeq l) ∧
          iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT ≠ 0 ∧
          0 < ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
            ‖iterEP z_RI Z_II (ZSeq l) z_IT g i‖ *
              Real.sin (Complex.arg (iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT) -
                Complex.arg (iterEP z_RI Z_II (ZSeq l) z_IT g i)) ^ 2) :=
        fun h ↦ hcond ⟨h.2.1, h.2.2⟩
      have hδ0 : δSeq l = 0 := by
        change (stepFn (ZSeq l) l).2 = 0
        dsimp only [stepFn]
        split_ifs
        rfl
      have hOm0 : optOmegaMatrix G Mbar z_RT z_RI Z_II (ZSeq l) z_IT (δSeq l) = 0 := by
        rw [hδ0]
        ext i j
        simp [optOmegaMatrix_def, bdRisImpedance_apply, reconstructSymmBlock_apply]
      rw [hZ_rec l, hOm0, bdRisUpdate_zero]
  have hMono : Monotone (fun l ↦ ‖iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT‖ ^ 2) :=
    monotone_nat_of_le_succ hstep_mono
  have hδ_tendsto : Filter.Tendsto δSeq Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat hδ_nonneg hδ_le_inv
  obtain ⟨B_a, _, hB_a⟩ := iterCoeffA_sq_bounded_of_isStrictlyPassive z_RT z_RI hII z_IT
  have hBdd : BddAbove (Set.range fun l ↦ ‖iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT‖ ^ 2) :=
    ⟨B_a, by rintro y ⟨l, rfl⟩; exact hB_a (ZSeq l) (hGroup l)⟩
  let L : ℝ := ⨆ l, ‖iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT‖ ^ 2
  have hTendA : Filter.Tendsto (fun l ↦ ‖iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT‖ ^ 2)
      Filter.atTop (nhds L) := tendsto_atTop_ciSup hMono hBdd
  obtain ⟨Binv, hBinv0, hBinv⟩ := uniform_bdRis_inv_bound_of_isStrictlyPassive hII
  let Ca : ℝ := ‖z_RT‖ + (∑ i, ‖z_RI i‖) * Binv * ‖z_IT‖
  let Ce : ℝ := (Mbar : ℝ) * (∑ i, ‖z_RI i‖) * Binv ^ 2 * ‖z_IT‖
  have hSurr_tendsto :
      Filter.Tendsto (fun l ↦ surrogateGain G Mbar z_RT z_RI Z_II (ZSeq l) z_IT (δSeq l))
        Filter.atTop (nhds L) := by
    have hlow : ∀ l, ‖iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT‖ ^ 2 ≤
        surrogateGain G Mbar z_RT z_RI Z_II (ZSeq l) z_IT (δSeq l) := fun l ↦ by
      have h := surrogateGain_sub_iterCoeffA_sq_le z_RT z_RI z_IT (hδ_nonneg l)
        (hBinv (ZSeq l) (hGroup l))
      linarith [h.1]
    have hupp : ∀ l, surrogateGain G Mbar z_RT z_RI Z_II (ZSeq l) z_IT (δSeq l) ≤
        ‖iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT‖ ^ 2 +
          (2 * Ca * Ce * δSeq l + 2 * Ce ^ 2 * δSeq l ^ 2) := fun l ↦ by
      have h := surrogateGain_sub_iterCoeffA_sq_le z_RT z_RI z_IT (hδ_nonneg l)
        (hBinv (ZSeq l) (hGroup l))
      dsimp only [Ca, Ce]
      linarith [h.2]
    have hlim_upp :
        Filter.Tendsto (fun l ↦ ‖iterCoeffA z_RT z_RI Z_II (ZSeq l) z_IT‖ ^ 2 +
            (2 * Ca * Ce * δSeq l + 2 * Ce ^ 2 * δSeq l ^ 2))
          Filter.atTop (nhds L) := by
      have h0 : Filter.Tendsto (fun l ↦ 2 * Ca * Ce * δSeq l + 2 * Ce ^ 2 * δSeq l ^ 2)
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds.mul hδ_tendsto).add
          (tendsto_const_nhds.mul (hδ_tendsto.pow 2))
      simpa using hTendA.add h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hTendA hlim_upp hlow hupp
  exact ⟨δSeq, ZSeq, rfl, hδ_nonneg, hZ_rec, hGroup, hstrict, hMono, hδ_tendsto, L,
    hTendA, hSurr_tendsto⟩

/-- Joint non-vacuity witness for `exists_delta_iterCoeffA_sq_gt` and
`exists_adaptive_bdRisSeq_converges`: constructs a strictly passive coupled `2 × 2` mutual-coupling
matrix `Z_II` (`Z_II 0 1 ≠ 0`) and valid `IsGroupBDRISImpedance Z_I0` where both non-stationary
hypotheses (`a^0 ≠ 0` and `∑ g i, ‖(e_g^0 P)_i‖ sin² θ_{g,i} > 0`) hold simultaneously. -/
theorem jointNonVacuity_convergence_witness :
    let Z_II : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
      Matrix.of fun i j ↦ if i = j then (1 : ℂ) else (1 / 2 : ℂ)
    let b₀ : Fin (2 * 1) → ℂ := fun i ↦ if i = 0 then -Complex.I else 1
    let c₀ : Fin (2 * 1) → ℂ := fun i ↦ if i = 0 then 1 else -Complex.I
    let z_RI : Fin (2 * 1) → ℂ := b₀ ᵥ* Z_II
    let z_IT : Fin (2 * 1) → ℂ := Z_II *ᵥ c₀
    let z_RT : ℂ := 1 + z_RI ⬝ᵥ c₀
    let Z_I0 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ := 0
    IsStrictlyPassive Z_II ∧
      Z_II 0 1 ≠ 0 ∧
      IsGroupBDRISImpedance Z_I0 ∧
      IsUnit (Z_II + Z_I0) ∧
      iterCoeffA z_RT z_RI Z_II Z_I0 z_IT ≠ 0 ∧
      0 < ∑ g : Fin 2, ∑ i : Fin (1 * (1 + 1) / 2),
        ‖iterEP z_RI Z_II Z_I0 z_IT g i‖ *
          Real.sin (Complex.arg (iterCoeffA z_RT z_RI Z_II Z_I0 z_IT) -
            Complex.arg (iterEP z_RI Z_II Z_I0 z_IT g i)) ^ 2 := by
  intro Z_II b₀ c₀ z_RI z_IT z_RT Z_I0
  have hII : IsStrictlyPassive Z_II := by
    rw [isStrictlyPassive_iff]
    intro x hx
    have hsum2 : ∀ f : Fin (2 * 1) → ℂ, ∑ i : Fin (2 * 1), f i = f 0 + f 1 := Fin.sum_univ_two
    have hre :
        (star x ⬝ᵥ (Z_II *ᵥ x)).re =
          (1 / 2 : ℝ) * (Complex.normSq (x 0) + Complex.normSq (x 1) +
            Complex.normSq (x 0 + x 1)) := by
      simp only [Z_II, dotProduct, Matrix.mulVec, hsum2, Matrix.of_apply, ↓reduceIte,
        show ((0 : Fin (2 * 1)) = 1) ↔ False by decide,
        show ((1 : Fin (2 * 1)) = 0) ↔ False by decide]
      simp only [Complex.add_re, Complex.mul_re, Complex.normSq_apply, Complex.add_im]
      norm_num
      ring
    rw [hre]
    have hpos : 0 < Complex.normSq (x 0) + Complex.normSq (x 1) := by
      by_cases h0 : x 0 = 0
      · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> simp [h0, h1])
        exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h1)
      · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h0) (Complex.normSq_nonneg _)
    linarith [Complex.normSq_nonneg (x 0 + x 1)]
  have hOff : Z_II 0 1 ≠ 0 := by simp [Z_II]
  have hI0 : IsGroupBDRISImpedance Z_I0 := by
    rw [show Z_I0 = Matrix.diagonal fun _ ↦ Complex.I * ((0 : ℝ) : ℂ) by ext i j; simp [Z_I0]]
    exact isGroupBDRISImpedance_diagonal 2 1 (fun _ ↦ 0)
  have hU : IsUnit (Z_II + Z_I0) := by
    rw [show Z_I0 = 0 from rfl, add_zero]
    exact isUnit_of_isStrictlyPassive hII
  have hDet : IsUnit Z_II.det :=
    (Matrix.isUnit_iff_isUnit_det Z_II).mp (isUnit_of_isStrictlyPassive hII)
  have hb0 : iterVecB z_RI Z_II Z_I0 = b₀ := by
    rw [iterVecB_def, show Z_I0 = 0 from rfl, add_zero, show z_RI = b₀ ᵥ* Z_II from rfl,
      Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv Z_II hDet, Matrix.vecMul_one]
  have hc0 : iterVecC Z_II Z_I0 z_IT = c₀ := by
    rw [iterVecC_def, show Z_I0 = 0 from rfl, add_zero, show z_IT = Z_II *ᵥ c₀ from rfl,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Z_II hDet, Matrix.one_mulVec]
  have ha0 : iterCoeffA z_RT z_RI Z_II Z_I0 z_IT = 1 := by
    rw [iterCoeffA_def, show Z_I0 = 0 from rfl, add_zero,
      show z_IT = Z_II *ᵥ c₀ from rfl, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Z_II hDet,
      Matrix.one_mulVec, show z_RT = 1 + z_RI ⬝ᵥ c₀ from rfl]
    ring
  have hp : (finProdFinEquiv.symm (0 : Fin (1 * 1))) = (0, 0) :=
    finProdFinEquiv.injective (Fin.ext (by simp))
  have hg0 : groupEquiv 2 1 (0, 0) = 0 := Fin.ext (by norm_num [groupEquiv_val])
  have hg1 : groupEquiv 2 1 (0, 1) = 1 := Fin.ext (by norm_num [groupEquiv_val])
  have he0 : ∀ g : Fin 2, iterEP z_RI Z_II Z_I0 z_IT g 0 = -Complex.I := fun g ↦ by
    rw [iterEP_def, vecMul, dotProduct, Fin.sum_univ_one]
    simp only [iterVecEFlat_apply, duplicationMatrix_apply, hp, symTriIndex_def, Fin.val_zero,
      le_refl, ↓reduceIte, mul_one, groupSlice_apply, hb0, hc0]
    fin_cases g
    · simp [hg0, b₀, c₀]
    · simp [hg1, b₀, c₀]
  have hsin : Real.sin (Complex.arg (1 : ℂ) - Complex.arg (-Complex.I)) = 1 := by
    have hexp :
        Complex.exp (Complex.I * ↑(Complex.arg (1 : ℂ) - Complex.arg (-Complex.I))) =
          Complex.I := by
      have harg : Complex.arg (-Complex.I) = -(Real.pi / 2) := by
        simp [Complex.arg_neg_I]
      rw [Complex.arg_one, harg, zero_sub, neg_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
        mul_comm Complex.I _, Complex.exp_pi_div_two_mul_I]
    have him := congrArg Complex.im hexp
    rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_im, Complex.I_im] at him
    exact him
  refine ⟨hII, hOff, hI0, hU, by simp [ha0], ?_⟩
  have hsum1 : ∀ f : Fin (1 * (1 + 1) / 2) → ℝ, ∑ i, f i = f 0 := Fin.sum_univ_one
  simp only [Fin.sum_univ_two, hsum1, ha0, he0 0, he0 1, norm_neg, Complex.norm_I, hsin, one_pow,
    mul_one]
  norm_num

end ConvergenceRepairs

end Papers.arxiv_2310_02708
