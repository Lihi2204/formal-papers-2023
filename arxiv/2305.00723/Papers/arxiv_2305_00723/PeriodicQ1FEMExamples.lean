module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, James Jackaman, Davide
   Murari, Brynjulf Owren, "Predictions Based on Pixel Data: Insights from PDEs and Finite
   Differences", arXiv:2305.00723, https://arxiv.org/abs/2305.00723. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00723.PeriodicQ1FEM

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Concrete `Q₁` FEM Witnesses, Discrepancy Counterexamples, and Initial-Condition Periodicity

Concrete `p = 2` witnesses, counterexamples, and Appendix A initial-condition periodicity lemmas
for `Papers.arxiv_2305_00723.PeriodicQ1FEM` (`arXiv:2305.00723`):

1. **Strict discrete heat dissipation & line-667 discrepancy** (`exists_nontrivial_q1_heat_step`).
2. **Repaired Fisher equilibrium & printed-sign discrepancy** (`fisherCNWeakResidual_const_one`,
   `fisherCNWeakResidual_printed_sign_const_one_ne_zero`).
3. **`L²([0, 1]²)` vs unweighted matrix Frobenius norm counterexample**
   (`q1_l2_norm_preserved_frob_norm_counterexample`).
4. **Section 6.2 vs Appendix A.2 CFL step evaluation** (`heat_cfl_time_step_eval`).
5. **Appendix A initial-condition periodicity and parity** (`linAdvInitCond_periodic_x`,
   `linAdvInitCond_periodic_y`, `heatInitCond_periodic_of_even`,
   `heatInitCond_antiperiodic_of_odd`).
-/

public section

namespace Papers.arxiv_2305_00723

open scoped Matrix.Norms.Frobenius

private lemma integral_split_half {f g₁ g₂ : ℝ → ℝ}
    (hf1 : IntervalIntegrable f MeasureTheory.volume 0 (1 / 2))
    (hf2 : IntervalIntegrable f MeasureTheory.volume (1 / 2) 1)
    (h1 : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), f x = g₁ x)
    (h2 : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1, f x = g₂ x) :
    (∫ x in (0 : ℝ)..1, f x) =
      (∫ x in (0 : ℝ)..(1 / 2), g₁ x) + ∫ x in (1 / 2 : ℝ)..1, g₂ x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hf1 hf2]
  have hae1 : ∀ᵐ x, x ∈ Set.uIoc (0 : ℝ) (1 / 2) → f x = g₁ x := by
    filter_upwards
      [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (1 / 2 : ℝ))]
      with x hx hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem; exact h1 x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩
  have hae2 : ∀ᵐ x, x ∈ Set.uIoc (1 / 2 : ℝ) 1 → f x = g₂ x := by
    filter_upwards
      [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (1 : ℝ))]
      with x hx hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem; exact h2 x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩
  rw [intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2]

private lemma hat_two_integrals :
    (∫ x in (0 : ℝ)..1, periodicHat1D 2 0 x - periodicHat1D 2 1 x) = 0 ∧
    (∫ x in (0 : ℝ)..1, (periodicHat1D 2 0 x - periodicHat1D 2 1 x) ^ 2) = 1 / 3 ∧
    (∫ x in (0 : ℝ)..1, (periodicHatDeriv1D 2 0 x - periodicHatDeriv1D 2 1 x) ^ 2) = 16 := by
  have hd_cont : Continuous (fun x ↦ periodicHat1D 2 0 x - periodicHat1D 2 1 x) :=
    (periodicHat1D_continuous (by decide) 0).sub (periodicHat1D_continuous (by decide) 1)
  have hcell :
      (∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), periodicHat1D 2 0 x - periodicHat1D 2 1 x = 1 - 4 * x) ∧
      (∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1, periodicHat1D 2 0 x - periodicHat1D 2 1 x = 4 * x - 3) := by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hfl0 : Int.floor (x - 0 * (1 / (2 : ℝ))) = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hfl1 : Int.floor (x - 1 * (1 / (2 : ℝ))) = -1 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2]⟩
      simp only [periodicHat1D_def, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat]
      rw [hfl0, hfl1]; norm_num at hx ⊢; split_ifs <;> linarith [hx.1, hx.2]
    · have hfl0 : Int.floor (x - 0 * (1 / (2 : ℝ))) = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hfl1 : Int.floor (x - 1 * (1 / (2 : ℝ))) = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [periodicHat1D_def, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat]
      rw [hfl0, hfl1]; norm_num at hx ⊢; split_ifs <;> linarith [hx.1, hx.2]
  have hI1 : (∫ x in (0 : ℝ)..1, periodicHat1D 2 0 x - periodicHat1D 2 1 x) = 0 := by
    have h1 :
        (∫ x in (0 : ℝ)..(1 / 2), 1 - 4 * x) =
          ((1 / 2 : ℝ) - 2 * (1 / 2 : ℝ) ^ 2) - (0 - 2 * (0 : ℝ) ^ 2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ x - 2 * x ^ 2)
        (fun x _ ↦
          ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).const_mul 2)).congr_deriv
            (by norm_num; ring))
        ((by fun_prop : Continuous fun x : ℝ ↦ 1 - 4 * x).intervalIntegrable _ _)
    have h2 :
        (∫ x in (1 / 2 : ℝ)..1, 4 * x - 3) =
          (2 * (1 : ℝ) ^ 2 - 3 * 1) - (2 * (1 / 2 : ℝ) ^ 2 - 3 * (1 / 2)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ 2 * x ^ 2 - 3 * x)
        (fun x _ ↦
          (((hasDerivAt_pow 2 x).const_mul 2).sub ((hasDerivAt_id' x).const_mul 3)).congr_deriv
            (by norm_num; ring))
        ((by fun_prop : Continuous fun x : ℝ ↦ 4 * x - 3).intervalIntegrable _ _)
    rw [integral_split_half (hd_cont.intervalIntegrable _ _) (hd_cont.intervalIntegrable _ _)
      hcell.1 hcell.2, h1, h2]
    norm_num
  have hI2 : (∫ x in (0 : ℝ)..1, (periodicHat1D 2 0 x - periodicHat1D 2 1 x) ^ 2) = 1 / 3 := by
    have hd2_cont : Continuous (fun x ↦ (periodicHat1D 2 0 x - periodicHat1D 2 1 x) ^ 2) :=
      hd_cont.pow 2
    have h1 :
        (∫ x in (0 : ℝ)..(1 / 2), (1 - 4 * x) ^ 2) =
          -((1 - 4 * (1 / 2 : ℝ)) ^ 3) / 12 - -((1 - 4 * (0 : ℝ)) ^ 3) / 12 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ -((1 - 4 * x) ^ 3) / 12)
        (fun x _ ↦ by
          have hlin : HasDerivAt (fun z ↦ 1 - 4 * z) (-4) x :=
            ((hasDerivAt_const x 1).sub ((hasDerivAt_id' x).const_mul 4)).congr_deriv (by ring)
          exact ((hlin.pow 3).neg.div_const 12).congr_deriv (by norm_num; ring))
        ((by fun_prop : Continuous fun x : ℝ ↦ (1 - 4 * x) ^ 2).intervalIntegrable _ _)
    have h2 :
        (∫ x in (1 / 2 : ℝ)..1, (4 * x - 3) ^ 2) =
          (4 * (1 : ℝ) - 3) ^ 3 / 12 - (4 * (1 / 2 : ℝ) - 3) ^ 3 / 12 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ (4 * x - 3) ^ 3 / 12)
        (fun x _ ↦ by
          have hlin : HasDerivAt (fun z ↦ 4 * z - 3) 4 x :=
            (((hasDerivAt_id' x).const_mul 4).sub (hasDerivAt_const x 3)).congr_deriv (by ring)
          exact ((hlin.pow 3).div_const 12).congr_deriv (by norm_num; ring))
        ((by fun_prop : Continuous fun x : ℝ ↦ (4 * x - 3) ^ 2).intervalIntegrable _ _)
    rw [integral_split_half (hd2_cont.intervalIntegrable _ _) (hd2_cont.intervalIntegrable _ _)
      (fun x hx ↦ by rw [hcell.1 x hx]) (fun x hx ↦ by rw [hcell.2 x hx]), h1, h2]
    norm_num
  have hI3 :
      (∫ x in (0 : ℝ)..1, (periodicHatDeriv1D 2 0 x - periodicHatDeriv1D 2 1 x) ^ 2) = 16 := by
    have hdd_int :
        IntervalIntegrable (fun x ↦ (periodicHatDeriv1D 2 0 x - periodicHatDeriv1D 2 1 x) ^ 2)
          MeasureTheory.volume 0 1 := by
      convert ((intervalIntegrable_periodicHatDeriv1D_mul (by decide : 2 ≤ 2) 0 0).sub
        ((intervalIntegrable_periodicHatDeriv1D_mul (by decide : 2 ≤ 2) 0 1).const_mul 2)).add
        (intervalIntegrable_periodicHatDeriv1D_mul (by decide : 2 ≤ 2) 1 1) using 1; ext x; ring
    have hs1 : Set.uIcc (0 : ℝ) (1 / 2) ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_right (by norm_num)
    have hs2 : Set.uIcc (1 / 2 : ℝ) 1 ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_left (by norm_num)
    have hcell_d (k : Fin 2) (x : ℝ)
        (hx : x ∈ Set.Ioo ((k.1 : ℝ) * (1 / 2)) (((k.1 + 1 : ℕ) : ℝ) * (1 / 2))) :
        (periodicHatDeriv1D 2 0 x - periodicHatDeriv1D 2 1 x) ^ 2 = 16 := by
      have h0 := (periodicHat1D_cell_deriv (by decide : 2 ≤ 2) 0 k).2 x (by simpa using hx)
      have h1 := (periodicHat1D_cell_deriv (by decide : 2 ≤ 2) 1 k).2 x (by simpa using hx)
      fin_cases k <;> norm_num at h0 h1 <;> rw [h0, h1] <;>
        simp [periodicHatDeriv1D_def] <;> norm_num
    rw [integral_split_half (hdd_int.mono_set hs1) (hdd_int.mono_set hs2)
      (fun x hx ↦ hcell_d 0 x (by simpa using hx)) (fun x hx ↦ hcell_d 1 x (by simpa using hx))]
    simp; norm_num
  exact ⟨hI1, hI2, hI3⟩

private lemma squareIntegral_x_mode_sq (a b : ℝ) :
    squareIntegral (fun x _ ↦
      (a + b * (periodicHat1D 2 0 x - periodicHat1D 2 1 x)) ^ 2) =
    a ^ 2 + b ^ 2 / 3 := by
  let d : ℝ → ℝ := fun x ↦ periodicHat1D 2 0 x - periodicHat1D 2 1 x
  have hd_cont : Continuous d :=
    (periodicHat1D_continuous (by decide : 2 ≤ 2) 0).sub
      (periodicHat1D_continuous (by decide : 2 ≤ 2) 1)
  have hd2_cont : Continuous (fun x ↦ (d x) ^ 2) := hd_cont.pow 2
  rcases hat_two_integrals with ⟨hd1, hd2, _⟩
  have hsq (x : ℝ) :
      (a + b * d x) ^ 2 = a ^ 2 + (2 * a * b) * d x + b ^ 2 * (d x) ^ 2 := by ring
  simp only [squareIntegral_def, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [intervalIntegral.integral_congr (fun x _ ↦ hsq x),
    intervalIntegral.integral_add
      (intervalIntegrable_const.add ((hd_cont.intervalIntegrable 0 1).const_mul _))
      ((hd2_cont.intervalIntegrable 0 1).const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const
      ((hd_cont.intervalIntegrable 0 1).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hd1, hd2]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  ring

private lemma squareIntegral_const_one_eq {p : ℕ} (hp : 2 ≤ p)
    (f : ℝ → ℝ → ℝ) (c : ℝ)
    (hf : ∀ x y,
      periodicQ1GradX (Matrix.of fun _ _ : Fin p ↦ (1 : ℝ)) x y = 0 →
      periodicQ1GradY (Matrix.of fun _ _ : Fin p ↦ (1 : ℝ)) x y = 0 →
      f x y = c) :
    squareIntegral f = c := by
  let U_one : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun _ _ ↦ 1
  simp only [squareIntegral_def]
  have haex : ∀ᵐ x, x ∈ Set.uIoc (0 : ℝ) 1 → (∫ y in (0 : ℝ)..1, f x y) = c := by
    filter_upwards [sum_periodicHatDeriv1D_ae_zero hp] with x hx hxmem
    have hgx (y : ℝ) : periodicQ1GradX U_one x y = 0 := by
      simp only [periodicQ1GradX_def, U_one, Matrix.of_apply, one_mul, ← Finset.mul_sum,
        ← Finset.sum_mul, hx hxmem, zero_mul]
    have haey : ∀ᵐ y, y ∈ Set.uIoc (0 : ℝ) 1 → f x y = c := by
      filter_upwards [sum_periodicHatDeriv1D_ae_zero hp] with y hy hymem
      have hgy : periodicQ1GradY U_one x y = 0 := by
        simp only [periodicQ1GradY_def, U_one, Matrix.of_apply, one_mul, ← Finset.mul_sum,
          hy hymem, mul_zero, Finset.sum_const_zero]
      exact hf x y (hgx y) hgy
    rw [intervalIntegral.integral_congr_ae haey]; simp
  rw [intervalIntegral.integral_congr_ae haex]; simp

/-- Non-vacuity and strict dissipation witness for the doubly periodic `Q₁` Crank–Nicolson heat
scheme (`p = 2`, `α = 0.01`, `δt = 0.024`, ), also demonstrating that
the printed line-667 identity without `2 δt` fails (`E₁ ≠ E₀ - α ∫_Ω ‖∇ U_{1/2}‖²`). -/
theorem exists_nontrivial_q1_heat_step :
    ∃ (U₀ U₁ : Matrix (Fin 2) (Fin 2) ℝ),
      U₀ ≠ 0 ∧
      (∀ V : Matrix (Fin 2) (Fin 2) ℝ,
        heatCNWeakResidual (0.01 : ℝ) (0.024 : ℝ) U₀ U₁ V = 0) ∧
      squareIntegral (fun x y ↦ (periodicQ1Eval U₁ x y) ^ 2) <
        squareIntegral (fun x y ↦ (periodicQ1Eval U₀ x y) ^ 2) ∧
      squareIntegral (fun x y ↦ (periodicQ1Eval U₁ x y) ^ 2) ≠
        squareIntegral (fun x y ↦ (periodicQ1Eval U₀ x y) ^ 2) -
          (0.01 : ℝ) * squareIntegral (fun x y ↦
            (periodicQ1GradX ((1 / 2 : ℝ) • (U₀ + U₁)) x y) ^ 2 +
              (periodicQ1GradY ((1 / 2 : ℝ) • (U₀ + U₁)) x y) ^ 2) := by
  let U₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-1, -1]]
  let c : ℝ := 3107 / 3143
  let U₁ : Matrix (Fin 2) (Fin 2) ℝ := c • U₀
  let d : ℝ → ℝ := fun x ↦ periodicHat1D 2 0 x - periodicHat1D 2 1 x
  let dd : ℝ → ℝ := fun x ↦ periodicHatDeriv1D 2 0 x - periodicHatDeriv1D 2 1 x
  have hsum1 (z : ℝ) : periodicHat1D 2 0 z + periodicHat1D 2 1 z = 1 := by
    have h := sum_periodicHat1D_eq_one (by decide : 2 ≤ 2) z; rwa [Fin.sum_univ_two] at h
  have hU₀_ev (s x y : ℝ) : periodicQ1Eval (s • U₀) x y = s * d x := by
    simp only [periodicQ1Eval_def, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, U₀,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, d]
    linear_combination (s * (periodicHat1D 2 0 x - periodicHat1D 2 1 x)) * hsum1 y
  have hU₀_gx (s x y : ℝ) : periodicQ1GradX (s • U₀) x y = s * dd x := by
    simp only [periodicQ1GradX_def, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, U₀,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dd]
    linear_combination (s * (periodicHatDeriv1D 2 0 x - periodicHatDeriv1D 2 1 x)) * hsum1 y
  have hU₀_gy (s x y : ℝ) :
      periodicQ1GradY (s • U₀) x y =
        s * d x * (periodicHatDeriv1D 2 0 y + periodicHatDeriv1D 2 1 y) := by
    simp only [periodicQ1GradY_def, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, U₀,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, d]; ring
  have hhalf : (1 / 2 : ℝ) • (U₀ + U₁) = ((1 + c) / 2) • U₀ := by
    ext i j; simp [U₁, smul_eq_mul]; ring
  rcases hat_two_integrals with ⟨hd1, hd2, hdd2⟩
  have hweak (V : Matrix (Fin 2) (Fin 2) ℝ) :
      heatCNWeakResidual (0.01 : ℝ) (0.024 : ℝ) U₀ U₁ V = 0 := by
    rw [heatCNWeakResidual_def]; dsimp only; rw [hhalf]; simp only [squareIntegral_def]
    let w₀ : ℝ → ℝ := fun y ↦ V 0 0 * periodicHat1D 2 0 y + V 0 1 * periodicHat1D 2 1 y
    let w₁ : ℝ → ℝ := fun y ↦ V 1 0 * periodicHat1D 2 0 y + V 1 1 * periodicHat1D 2 1 y
    let J₀ : ℝ := ∫ y in (0 : ℝ)..1, w₀ y
    let J₁ : ℝ := ∫ y in (0 : ℝ)..1, w₁ y
    have hw_int (a b : ℝ) :
        IntervalIntegrable (fun y ↦ a * periodicHat1D 2 0 y + b * periodicHat1D 2 1 y)
          MeasureTheory.volume 0 1 :=
      ((periodicHat1D_continuous (by decide : 2 ≤ 2) 0).const_mul _ |>.add
        ((periodicHat1D_continuous (by decide : 2 ≤ 2) 1).const_mul _)).intervalIntegrable 0 1
    have hinner (x : ℝ) :
        (∫ y in (0 : ℝ)..1,
          ((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / (0.024 : ℝ)) *
              periodicQ1Eval V x y +
            (0.01 : ℝ) *
              (periodicQ1GradX (((1 + c) / 2) • U₀) x y * periodicQ1GradX V x y +
                periodicQ1GradY (((1 + c) / 2) • U₀) x y * periodicQ1GradY V x y)) =
        (((c - 1) / (0.024 : ℝ)) * d x * periodicHat1D 2 0 x +
            ((0.01 : ℝ) * ((1 + c) / 2)) * dd x * periodicHatDeriv1D 2 0 x) * J₀ +
          (((c - 1) / (0.024 : ℝ)) * d x * periodicHat1D 2 1 x +
            ((0.01 : ℝ) * ((1 + c) / 2)) * dd x * periodicHatDeriv1D 2 1 x) * J₁ := by
      let b₀ : ℝ := ((c - 1) / (0.024 : ℝ)) * d x * periodicHat1D 2 0 x +
        ((0.01 : ℝ) * ((1 + c) / 2)) * dd x * periodicHatDeriv1D 2 0 x
      let b₁ : ℝ := ((c - 1) / (0.024 : ℝ)) * d x * periodicHat1D 2 1 x +
        ((0.01 : ℝ) * ((1 + c) / 2)) * dd x * periodicHatDeriv1D 2 1 x
      have hae :
          ∀ᵐ y, y ∈ Set.uIoc (0 : ℝ) 1 →
            ((periodicQ1Eval U₁ x y - periodicQ1Eval U₀ x y) / (0.024 : ℝ)) *
                periodicQ1Eval V x y +
              (0.01 : ℝ) *
                (periodicQ1GradX (((1 + c) / 2) • U₀) x y * periodicQ1GradX V x y +
                  periodicQ1GradY (((1 + c) / 2) • U₀) x y * periodicQ1GradY V x y) =
            b₀ * w₀ y + b₁ * w₁ y := by
        filter_upwards [sum_periodicHatDeriv1D_ae_zero (by decide : 2 ≤ 2)] with y hy hymem
        rw [Fin.sum_univ_two] at hy
        have hgy0 : periodicQ1GradY (((1 + c) / 2) • U₀) x y = 0 := by
          rw [hU₀_gy, hy hymem, mul_zero]
        have hU0 : periodicQ1Eval U₀ x y = d x := by simpa using hU₀_ev 1 x y
        rw [hU₀_ev c x y, hU0, hU₀_gx ((1 + c) / 2) x y, hgy0, zero_mul, add_zero]
        simp only [periodicQ1Eval_def, periodicQ1GradX_def, Fin.sum_univ_two, b₀, b₁, w₀, w₁]
        ring
      rw [intervalIntegral.integral_congr_ae hae,
        intervalIntegral.integral_add ((hw_int _ _).const_mul b₀) ((hw_int _ _).const_mul b₁),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp_rw [hinner]
    have hd_cont : Continuous d :=
      (periodicHat1D_continuous (by decide : 2 ≤ 2) 0).sub
        (periodicHat1D_continuous (by decide : 2 ≤ 2) 1)
    have hd2_cont : Continuous (fun x ↦ (d x) ^ 2) := hd_cont.pow 2
    have haex :
        ∀ᵐ x, x ∈ Set.uIoc (0 : ℝ) 1 →
          (((c - 1) / (0.024 : ℝ)) * d x * periodicHat1D 2 0 x +
              ((0.01 : ℝ) * ((1 + c) / 2)) * dd x * periodicHatDeriv1D 2 0 x) * J₀ +
            (((c - 1) / (0.024 : ℝ)) * d x * periodicHat1D 2 1 x +
              ((0.01 : ℝ) * ((1 + c) / 2)) * dd x * periodicHatDeriv1D 2 1 x) * J₁ =
          (((c - 1) / (0.024 : ℝ)) * ((J₀ + J₁) / 2)) * d x +
            (((J₀ - J₁) / 2) * ((c - 1) / (0.024 : ℝ))) * (d x) ^ 2 +
            (((J₀ - J₁) / 2) * ((0.01 : ℝ) * ((1 + c) / 2))) * (dd x) ^ 2 := by
      filter_upwards [sum_periodicHatDeriv1D_ae_zero (by decide : 2 ≤ 2)] with x hx hxmem
      rw [Fin.sum_univ_two] at hx
      have h1 := hsum1 x; have h2 := hx hxmem; dsimp [d, dd] at *
      linear_combination
        (((c - 1) / (0.024 : ℝ)) * d x * ((J₀ + J₁) / 2)) * h1 +
        (((0.01 : ℝ) * ((1 + c) / 2)) * dd x * ((J₀ + J₁) / 2)) * h2
    have hdd_int : IntervalIntegrable (fun x ↦ (dd x) ^ 2) MeasureTheory.volume 0 1 := by
      convert ((intervalIntegrable_periodicHatDeriv1D_mul (by decide : 2 ≤ 2) 0 0).sub
        ((intervalIntegrable_periodicHatDeriv1D_mul (by decide : 2 ≤ 2) 0 1).const_mul 2)).add
        (intervalIntegrable_periodicHatDeriv1D_mul (by decide : 2 ≤ 2) 1 1) using 1
      ext x; dsimp [dd]; ring
    rw [intervalIntegral.integral_congr_ae haex,
      intervalIntegral.integral_add
        (((hd_cont.intervalIntegrable 0 1).const_mul _).add
          ((hd2_cont.intervalIntegrable 0 1).const_mul _))
        (hdd_int.const_mul _),
      intervalIntegral.integral_add ((hd_cont.intervalIntegrable 0 1).const_mul _)
        ((hd2_cont.intervalIntegrable 0 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    dsimp [d, dd]; rw [hd1, hd2, hdd2]; norm_num [c]; ring
  have hE₀ : squareIntegral (fun x y ↦ (periodicQ1Eval U₀ x y) ^ 2) = 1 / 3 := by
    have hpt (x y : ℝ) : (periodicQ1Eval U₀ x y) ^ 2 = (0 + 1 * d x) ^ 2 := by
      have h0 : periodicQ1Eval U₀ x y = d x := by simpa using hU₀_ev 1 x y
      rw [h0]; ring
    simp_rw [hpt]; rw [squareIntegral_x_mode_sq 0 1]; norm_num
  have hE₁ : squareIntegral (fun x y ↦ (periodicQ1Eval U₁ x y) ^ 2) = c ^ 2 / 3 := by
    have hpt (x y : ℝ) : (periodicQ1Eval U₁ x y) ^ 2 = (0 + c * d x) ^ 2 := by
      rw [hU₀_ev c x y]; ring
    simp_rw [hpt]; rw [squareIntegral_x_mode_sq 0 c]; norm_num
  have hG :
      squareIntegral (fun x y ↦
        (periodicQ1GradX ((1 / 2 : ℝ) • (U₀ + U₁)) x y) ^ 2 +
          (periodicQ1GradY ((1 / 2 : ℝ) • (U₀ + U₁)) x y) ^ 2) =
        ((1 + c) / 2) ^ 2 * 16 := by
    rw [hhalf]; simp only [squareIntegral_def]
    have hinner (x : ℝ) :
        (∫ y in (0 : ℝ)..1,
          (periodicQ1GradX (((1 + c) / 2) • U₀) x y) ^ 2 +
            (periodicQ1GradY (((1 + c) / 2) • U₀) x y) ^ 2) =
        ((1 + c) / 2) ^ 2 * (dd x) ^ 2 := by
      have hae :
          ∀ᵐ y, y ∈ Set.uIoc (0 : ℝ) 1 →
            (periodicQ1GradX (((1 + c) / 2) • U₀) x y) ^ 2 +
              (periodicQ1GradY (((1 + c) / 2) • U₀) x y) ^ 2 =
            ((1 + c) / 2) ^ 2 * (dd x) ^ 2 := by
        filter_upwards [sum_periodicHatDeriv1D_ae_zero (by decide : 2 ≤ 2)] with y hy hymem
        rw [Fin.sum_univ_two] at hy
        rw [hU₀_gx ((1 + c) / 2) x y, hU₀_gy ((1 + c) / 2) x y, hy hymem]; ring
      rw [intervalIntegral.integral_congr_ae hae]; simp
    simp_rw [hinner, intervalIntegral.integral_const_mul]; rw [hdd2]
  refine ⟨U₀, U₁, ?_, hweak, ?_, ?_⟩
  · intro h0; have h00 : U₀ 0 0 = 0 := congrFun (congrFun h0 0) 0; simp [U₀] at h00
  · rw [hE₀, hE₁]; norm_num [c]
  · rw [hE₀, hE₁, hG]; norm_num [c]

/-- Constant-one equilibrium for the repaired Fisher Crank–Nicolson weak residual
(, line 702 repaired): `U₀ = U₁ = 1` satisfies
`fisherCNWeakResidual α δt U₀ U₁ V = 0` for every test matrix `V`. -/
theorem fisherCNWeakResidual_const_one {p : ℕ} (hp : 2 ≤ p) (α δt : ℝ) :
    let U_one : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun _ _ ↦ 1
    ∀ V : Matrix (Fin p) (Fin p) ℝ, fisherCNWeakResidual α δt U_one U_one V = 0 := by
  intro U_one V
  have hhalf : (1 / 2 : ℝ) • (U_one + U_one) = U_one := by
    ext i j; simp [U_one]; norm_num
  rw [fisherCNWeakResidual_def]; dsimp only; rw [hhalf]
  exact squareIntegral_const_one_eq hp _ 0 fun x y hgx hgy ↦ by
    rw [periodicQ1Eval_const_one hp x y, hgx, hgy]; ring

/-- Literal printed-sign discrepancy in Appendix A.3 (, line 702):
evaluating the line-702 integrand with `+ (1 / 3) * (U₁² + U₁ U₀ + U₀²)` on `U₀ = U₁ = V = 1`
gives `-2 ≠ 0`, rather than `0`. -/
theorem fisherCNWeakResidual_printed_sign_const_one_ne_zero {p : ℕ} (hp : 2 ≤ p) (α δt : ℝ) :
    let U_one : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun _ _ ↦ 1
    let U_half := (1 / 2 : ℝ) • (U_one + U_one)
    let printedRes := squareIntegral fun x y ↦
      ((periodicQ1Eval U_one x y - periodicQ1Eval U_one x y) / δt) * periodicQ1Eval U_one x y +
        α * (periodicQ1GradX U_half x y * periodicQ1GradX U_one x y +
          periodicQ1GradY U_half x y * periodicQ1GradY U_one x y) -
        (periodicQ1Eval U_half x y +
          (1 / 3 : ℝ) * ((periodicQ1Eval U_one x y) ^ 2 +
            periodicQ1Eval U_one x y * periodicQ1Eval U_one x y +
            (periodicQ1Eval U_one x y) ^ 2)) * periodicQ1Eval U_one x y
    printedRes = -(2 : ℝ) ∧ printedRes ≠ 0 := by
  intro U_one U_half printedRes
  have hhalf : U_half = U_one := by ext i j; simp [U_half, U_one]; norm_num
  have hval : printedRes = -(2 : ℝ) := by
    dsimp only [printedRes]; rw [hhalf]
    exact squareIntegral_const_one_eq hp _ (-(2 : ℝ)) fun x y hgx hgy ↦ by
      rw [periodicQ1Eval_const_one hp x y, hgx, hgy]; ring
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Counterexample clarifying Appendix A.1 (, line 633): preserving
the continuous `L²([0, 1]²)` finite element norm `∫_Ω U₁² = ∫_Ω U₀²` is equivalent to preserving
the mass-matrix weighted norm, not the unweighted matrix Frobenius norm `‖U₁‖ = ‖U₀‖`. -/
theorem q1_l2_norm_preserved_frob_norm_counterexample :
    ∃ (U₀ U₁ : Matrix (Fin 2) (Fin 2) ℝ),
      squareIntegral (fun x y ↦ (periodicQ1Eval U₁ x y) ^ 2) =
        squareIntegral (fun x y ↦ (periodicQ1Eval U₀ x y) ^ 2) ∧
      ‖U₁‖ ≠ ‖U₀‖ := by
  let U₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  let U₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 2], ![-1, -1]]
  have hsum1 (z : ℝ) : periodicHat1D 2 0 z + periodicHat1D 2 1 z = 1 := by
    have h := sum_periodicHat1D_eq_one (by decide : 2 ≤ 2) z; rwa [Fin.sum_univ_two] at h
  have hE₀ : squareIntegral (fun x y ↦ (periodicQ1Eval U₀ x y) ^ 2) = 1 := by
    have hpt (x y : ℝ) :
        (periodicQ1Eval U₀ x y) ^ 2 =
          (1 + 0 * (periodicHat1D 2 0 x - periodicHat1D 2 1 x)) ^ 2 := by
      simp only [periodicQ1Eval_def, Fin.sum_univ_two, U₀, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h1 :
          1 * periodicHat1D 2 0 x * periodicHat1D 2 0 y +
            1 * periodicHat1D 2 0 x * periodicHat1D 2 1 y +
            (1 * periodicHat1D 2 1 x * periodicHat1D 2 0 y +
              1 * periodicHat1D 2 1 x * periodicHat1D 2 1 y) = 1 := by
        linear_combination (periodicHat1D 2 0 y + periodicHat1D 2 1 y) * hsum1 x + hsum1 y
      rw [h1]; ring
    simp_rw [hpt]; rw [squareIntegral_x_mode_sq 1 0]; norm_num
  have hE₁ : squareIntegral (fun x y ↦ (periodicQ1Eval U₁ x y) ^ 2) = 1 := by
    have hpt (x y : ℝ) :
        (periodicQ1Eval U₁ x y) ^ 2 =
          ((1 / 2 : ℝ) + (3 / 2 : ℝ) * (periodicHat1D 2 0 x - periodicHat1D 2 1 x)) ^ 2 := by
      simp only [periodicQ1Eval_def, Fin.sum_univ_two, U₁, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h1 :
          2 * periodicHat1D 2 0 x * periodicHat1D 2 0 y +
            2 * periodicHat1D 2 0 x * periodicHat1D 2 1 y +
            ((-1) * periodicHat1D 2 1 x * periodicHat1D 2 0 y +
              (-1) * periodicHat1D 2 1 x * periodicHat1D 2 1 y) =
            (1 / 2 : ℝ) + (3 / 2 : ℝ) * (periodicHat1D 2 0 x - periodicHat1D 2 1 x) := by
        linear_combination
          (2 * periodicHat1D 2 0 x - periodicHat1D 2 1 x) * hsum1 y + (1 / 2 : ℝ) * hsum1 x
      rw [h1]
    simp_rw [hpt]; rw [squareIntegral_x_mode_sq (1 / 2) (3 / 2)]; norm_num
  refine ⟨U₀, U₁, by rw [hE₀, hE₁], fun hnorm ↦ ?_⟩
  have hn₀ : ‖U₀‖ = √4 := by
    rw [Matrix.frobenius_norm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      ← Real.sqrt_eq_rpow]
    simp [U₀]; norm_num
  have hn₁ : ‖U₁‖ = √10 := by
    rw [Matrix.frobenius_norm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      ← Real.sqrt_eq_rpow]
    simp [U₁]; norm_num
  rw [hn₁, hn₀] at hnorm
  have hsq : (√10) ^ 2 = (√4) ^ 2 := congrArg (· ^ 2) hnorm
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Section 6.2 (`line 523`) vs Appendix A.2 (`line 683`): at `p = 100` (`δx = 1 / 100`) and
`α = 0.01`, the CFL expression `0.24 * δx² / α` evaluates to `0.0024 ≠ 0.024`. -/
theorem heat_cfl_time_step_eval :
    let δx : ℝ := 1 / 100
    let α : ℝ := 0.01
    (0.24 : ℝ) * δx ^ 2 / α = 0.0024 ∧ (0.0024 : ℝ) ≠ 0.024 := by
  norm_num

/-- `linAdvInitCond` is `1`-periodic in `x`. -/
theorem linAdvInitCond_periodic_x (α₁ α₂ : ℕ) (x_s y_s x y : ℝ) :
    linAdvInitCond α₁ α₂ x_s y_s (x + 1) y = linAdvInitCond α₁ α₂ x_s y_s x y := by
  rw [linAdvInitCond_def, linAdvInitCond_def]
  have harg :
      2 * Real.pi * (α₁ : ℝ) * (x + 1 - x_s) =
        2 * Real.pi * (α₁ : ℝ) * (x - x_s) + (α₁ : ℕ) * (2 * Real.pi) := by
    ring
  rw [harg, Real.sin_add_nat_mul_two_pi]

/-- `linAdvInitCond` is `1`-periodic in `y`. -/
theorem linAdvInitCond_periodic_y (α₁ α₂ : ℕ) (x_s y_s x y : ℝ) :
    linAdvInitCond α₁ α₂ x_s y_s x (y + 1) = linAdvInitCond α₁ α₂ x_s y_s x y := by
  rw [linAdvInitCond_def, linAdvInitCond_def]
  have harg :
      2 * Real.pi * (α₂ : ℝ) * (y + 1 - y_s) =
        2 * Real.pi * (α₂ : ℝ) * (y - y_s) + (α₂ : ℕ) * (2 * Real.pi) := by
    ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

/-- For even `k`, `heatInitCond` is `1`-periodic in both `x` and `y`. -/
theorem heatInitCond_periodic_of_even {k : ℕ} (hk : Even k) (x_p y_p x y : ℝ) :
    heatInitCond k x_p y_p (x + 1) y = heatInitCond k x_p y_p x y ∧
      heatInitCond k x_p y_p x (y + 1) = heatInitCond k x_p y_p x y := by
  rw [heatInitCond_def, heatInitCond_def, heatInitCond_def]
  have hargx :
      (k : ℝ) * Real.pi * (x + 1 - x_p) = (k : ℝ) * Real.pi * (x - x_p) + k * Real.pi := by
    ring
  have hargy :
      (k : ℝ) * Real.pi * (y + 1 - y_p) = (k : ℝ) * Real.pi * (y - y_p) + k * Real.pi := by
    ring
  rw [hargx, hargy, Real.sin_add_nat_mul_pi, Real.sin_add_nat_mul_pi, hk.neg_one_pow]
  simp

/-- For odd `k` (such as `k ∈ {3, 5, 7}` in `\eqref{eq:heat:ic}` line 683), `heatInitCond` is
antiperiodic (`u₀(x + 1, y) = -u₀(x, y)`) rather than `1`-periodic unless restricted to nodal
interpolation on `[0, 1]²`. -/
theorem heatInitCond_antiperiodic_of_odd {k : ℕ} (hk : Odd k) (x_p y_p x y : ℝ) :
    heatInitCond k x_p y_p (x + 1) y = -heatInitCond k x_p y_p x y := by
  rw [heatInitCond_def, heatInitCond_def]
  have hargx :
      (k : ℝ) * Real.pi * (x + 1 - x_p) = (k : ℝ) * Real.pi * (x - x_p) + k * Real.pi := by
    ring
  rw [hargx, Real.sin_add_nat_mul_pi, hk.neg_one_pow]
  ring

end Papers.arxiv_2305_00723
