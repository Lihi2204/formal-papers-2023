module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reyhaneh Aghaei Saem, Ali Hamed Moosavian,
   "Classical Algorithm for the Mean Value problem over Short-Time Hamiltonian Evolutions",
   arXiv:2301.11420, https://arxiv.org/abs/2301.11420. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11420.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trotterization Error Bound and Schrödinger Unitary ODE (Section 4)

This module formalizes Section 4 of Reyhaneh Aghaei Saem and Ali Hamed Moosavian,
*Classical Algorithm for the Mean Value problem over Short-Time Hamiltonian Evolutions*
(`arXiv:2301.11420`), covering:

* **Section 4.1 (Theorem 2, `main.tex:178-191`)**: The `N`-step time-ordered Trotter approximation
  `W(T, N) = ∏_{j=1}^N exp(-(i/ℏ) δt H(j δt))` satisfies
  `‖W(T, N) - V(T)‖ ≤ T² / (2 N ℏ) * M'` and hence
  `‖W†(T, N) O W(T, N) - V†(T) O V(T)‖ ≤ (T² / (N ℏ)) * ‖O‖ * M' ≤ (6 T² / (N ℏ)) * ‖O‖ * M'`,
  where `M' = max_{0 ≤ t ≤ T} ‖H'(t)‖` is attained at some `t* ∈ [0, T]`.
* **Section 4.2 (eq. (14), `main.tex:197-203`)**: Equivalence between the time-ordered Dyson
  unitary evolution `U(t)`, the unitary Schrödinger ODE `i ℏ dU/dt = H(t) U(t)`, and the state
  Schrödinger ODE `i ℏ d|ψ(t)⟩/dt = H(t) |ψ(t)⟩`.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2301_11420.trotter_unitary_error`: `‖W(T, N) - V(T)‖ ≤ T² / (2 N ℏ) * M'`.
* `Papers.arxiv_2301_11420.theorem_2_sharp`: sharp Heisenberg error bound with constant `1`.
* `Papers.arxiv_2301_11420.theorem_2`: literal Theorem 2 (`main.tex:178-191`, eqs. (11)–(13))
  with `t* ∈ [0, T]` maximizing `‖H'(t)‖` and constant `6`.
* `Papers.arxiv_2301_11420.schrodinger_unitary_ode_iff`,
  `Papers.arxiv_2301_11420.schrodinger_state_ode_iff`: Section 4.2 ODE characterizations.
-/

public section

open Set intervalIntegral

namespace Papers.arxiv_2301_11420

section Trotterization

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [StarRing B] [CStarRing B] [StarModule ℂ B]

omit [NormedAlgebra ℂ B] [CompleteSpace B] [StarModule ℂ B] in
/-- Heisenberg conjugation difference for any two unitaries `W, V` and any operator `O`:
`‖W† O W - V† O V‖ ≤ 2 ‖O‖ ‖W - V‖`. -/
theorem norm_conj_sub_conj_le {W V : B} (hW : W ∈ unitary B) (hV : V ∈ unitary B) (O : B) :
    ‖star W * O * W - star V * O * V‖ ≤ 2 * ‖O‖ * ‖W - V‖ := by
  have hsplit : star W * O * W - star V * O * V =
      (star W - star V) * (O * W) + (star V * O) * (W - V) := by
    noncomm_ring
  rw [hsplit]
  have hVstar : star V ∈ unitary B := Unitary.star_mem hV
  have hstar_diff : ‖star W - star V‖ = ‖W - V‖ := by
    rw [← star_sub, norm_star]
  calc
    ‖(star W - star V) * (O * W) + (star V * O) * (W - V)‖
      ≤ ‖(star W - star V) * (O * W)‖ + ‖(star V * O) * (W - V)‖ := norm_add_le _ _
    _ ≤ ‖star W - star V‖ * ‖O * W‖ + ‖star V * O‖ * ‖W - V‖ := by
        gcongr <;> exact norm_mul_le _ _
    _ = ‖W - V‖ * ‖O‖ + ‖O‖ * ‖W - V‖ := by
        rw [hstar_diff, CStarRing.norm_mul_mem_unitary O hW,
          CStarRing.norm_mem_unitary_mul O hVstar]
    _ = 2 * ‖O‖ * ‖W - V‖ := by ring

/-- Exact one-step propagator `V(t₀ + s) V(t₀)†` from time `t₀` to `t₀ + s`. -/
private noncomputable def stepPropagator (ℏ : ℝ) (H : ℝ → B) (t₀ s : ℝ) : B :=
  dysonEvolution ℏ H (t₀ + s) * star (dysonEvolution ℏ H t₀)

/-- One-step error between the frozen-generator exponential `exp(-(i/ℏ) δt H(t₀ + δt))`
and the exact propagator `V(t₀ + δt) V(t₀)†` over `[t₀, t₀ + δt]`. -/
private theorem one_step_trotter_error {ℏ T M' : ℝ} (hℏ : 0 < ℏ)
    {H H' : ℝ → B} (hH : Continuous H) (hHerm : ∀ t, IsSelfAdjoint (H t))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt H (H' t) t)
    (hbound : ∀ t ∈ Icc 0 T, ‖H' t‖ ≤ M')
    {t₀ δt : ℝ} (hδt : 0 ≤ δt) (ht₀ : 0 ≤ t₀) (ht₁ : t₀ + δt ≤ T) :
    ‖NormedSpace.exp ((-(Complex.I / (ℏ : ℂ)) * (δt : ℂ)) • H (t₀ + δt)) -
        stepPropagator ℏ H t₀ δt‖ ≤ δt ^ 2 * M' / (2 * ℏ) := by
  let U : ℝ → B := fun s ↦ stepPropagator ℏ H t₀ s
  let E : ℝ → B := fun s ↦ dysonEvolution ℏ (fun _ ↦ H (t₀ + δt)) s
  let f : ℝ → B := fun s ↦ star (E s) * U s
  let p : ℝ → B := schrodingerGenerator ℏ H
  let pConst : B := schrodingerGenerator ℏ (fun _ ↦ H (t₀ + δt)) 0
  let f' : ℝ → B := fun s ↦ star (E s) * (p (t₀ + s) - pConst) * U s
  have hVt₀ : dysonEvolution ℏ H t₀ ∈ unitary B := dysonEvolution_mem_unitary ℏ hH hHerm t₀
  have hU_unit (s : ℝ) : U s ∈ unitary B :=
    mul_mem (dysonEvolution_mem_unitary ℏ hH hHerm (t₀ + s)) (Unitary.star_mem hVt₀)
  have hE_unit (s : ℝ) : E s ∈ unitary B :=
    dysonEvolution_mem_unitary ℏ continuous_const (fun _ ↦ hHerm (t₀ + δt)) s
  have hU0 : U 0 = 1 := by
    simp [U, stepPropagator, Unitary.mul_star_self_of_mem hVt₀]
  have hf0 : f 0 = 1 := by
    simp [f, E, hU0]
  have hEδt : E δt = NormedSpace.exp ((-(Complex.I / (ℏ : ℂ)) * (δt : ℂ)) • H (t₀ + δt)) := by
    change dysonEvolution ℏ (fun _ ↦ H (t₀ + δt)) δt = _
    rw [dysonEvolution_const]
    congr 1
    rw [← Complex.coe_smul, smul_smul, mul_comm]
  have hdiff_norm :
      ‖NormedSpace.exp ((-(Complex.I / (ℏ : ℂ)) * (δt : ℂ)) • H (t₀ + δt)) - U δt‖ =
        ‖f δt - f 0‖ := by
    rw [← hEδt, hf0]
    have hmul : E δt - U δt = -(E δt * (f δt - 1)) := by
      simp only [f, mul_sub, mul_one, ← mul_assoc, Unitary.mul_star_self_of_mem (hE_unit δt),
        one_mul]
      abel
    rw [hmul, norm_neg, CStarRing.norm_mem_unitary_mul _ (hE_unit δt)]
  have hU_deriv (s : ℝ) : HasDerivAt U (p (t₀ + s) * U s) s := by
    have h1 := (hasDerivAt_dysonEvolution ℏ hH (t₀ + s)).scomp s
      ((hasDerivAt_id s).const_add t₀)
    have h2 := h1.mul_const (star (dysonEvolution ℏ H t₀))
    refine h2.congr_deriv ?_
    simp [U, stepPropagator, p, mul_assoc]
  have hEstar_deriv (s : ℝ) : HasDerivAt (fun r ↦ star (E r)) (-(star (E s) * pConst)) s := by
    refine (hasDerivAt_star_dysonEvolution ℏ continuous_const
      (fun _ ↦ hHerm (t₀ + δt)) s).congr_deriv ?_
    simp only [E, pConst, schrodingerGenerator_eq]
  have hf_deriv (s : ℝ) : HasDerivAt f (f' s) s := by
    refine ((hEstar_deriv s).mul (hU_deriv s)).congr_deriv ?_
    simp only [f']
    noncomm_ring
  have hf'_cont : Continuous f' := by
    have h1 : Continuous (fun s ↦ star (E s)) :=
      continuous_star.comp (continuous_dysonEvolution ℏ continuous_const)
    have h2 : Continuous (fun s ↦ p (t₀ + s) - pConst) :=
      ((continuous_schrodingerGenerator ℏ hH).comp (continuous_const.add continuous_id)).sub
        continuous_const
    have h3 : Continuous U :=
      ((continuous_dysonEvolution ℏ hH).comp (continuous_const.add continuous_id)).mul
        continuous_const
    exact (h1.mul h2).mul h3
  have hftc : ∫ s in (0 : ℝ)..δt, f' s = f δt - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hf_deriv s)
      (hf'_cont.intervalIntegrable 0 δt)
  have hf'_bound : ∀ s ∈ Icc (0 : ℝ) δt, ‖f' s‖ ≤ (M' / ℏ) * (δt - s) := by
    intro s hs
    have hsub_Icc : Icc (t₀ + s) (t₀ + δt) ⊆ Icc 0 T := fun r hr ↦
      ⟨by linarith [hr.1, hs.1], by linarith [hr.2]⟩
    have hmvt : ‖H (t₀ + s) - H (t₀ + δt)‖ ≤ M' * ‖(t₀ + s) - (t₀ + δt)‖ := by
      have hconv := (convex_Icc (t₀ + s) (t₀ + δt)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := H) (f' := H') (C := M')
        (fun r hr ↦ (hderiv r (hsub_Icc hr)).hasDerivWithinAt)
        (fun r hr ↦ hbound r (hsub_Icc hr))
        (right_mem_Icc.mpr (by linarith [hs.2]))
        (left_mem_Icc.mpr (by linarith [hs.2]))
      simpa [norm_sub_rev] using hconv
    have hnorm_p : ‖p (t₀ + s) - pConst‖ = ‖H (t₀ + s) - H (t₀ + δt)‖ / ℏ := by
      simp only [p, pConst, schrodingerGenerator_eq, ← smul_sub, norm_smul, norm_neg, norm_div,
        Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℏ]
      ring
    have hdist : ‖(t₀ + s) - (t₀ + δt)‖ = δt - s := by
      rw [Real.norm_eq_abs]
      have hneg : (t₀ + s) - (t₀ + δt) = -(δt - s) := by ring
      rw [hneg, abs_neg, abs_of_nonneg (by linarith [hs.2])]
    calc
      ‖f' s‖ = ‖p (t₀ + s) - pConst‖ := by
        simp only [f']
        rw [CStarRing.norm_mul_mem_unitary _ (hU_unit s),
          CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hE_unit s))]
      _ = ‖H (t₀ + s) - H (t₀ + δt)‖ / ℏ := hnorm_p
      _ ≤ (M' * (δt - s)) / ℏ := by
        rw [← hdist]
        exact div_le_div_of_nonneg_right hmvt (le_of_lt hℏ)
      _ = (M' / ℏ) * (δt - s) := by ring
  have hint_le : ‖∫ s in (0 : ℝ)..δt, f' s‖ ≤ ∫ s in (0 : ℝ)..δt, (M' / ℏ) * (δt - s) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hδt ?_
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 δt)
    exact MeasureTheory.ae_of_all _ fun s hs ↦ hf'_bound s ⟨le_of_lt hs.1, hs.2⟩
  have hint_eval : ∫ s in (0 : ℝ)..δt, (M' / ℏ) * (δt - s) = δt ^ 2 * M' / (2 * ℏ) := by
    have hprim : ∀ s ∈ uIcc (0 : ℝ) δt,
        HasDerivAt (fun x ↦ -(M' / (2 * ℏ)) * (δt - x) ^ 2) ((M' / ℏ) * (δt - s)) s := by
      intro s _
      have h1 : HasDerivAt (fun x ↦ δt - x) (-1) s := (hasDerivAt_id s).const_sub δt
      have h2 := h1.pow 2
      have h3 := h2.const_mul (-(M' / (2 * ℏ)))
      refine h3.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 δt)]
    ring
  rw [hdiff_norm, ← hftc]
  exact hint_le.trans_eq hint_eval

/-- Telescoping unitary error bound for the `N`-step time-ordered Trotter formula:
`‖W(T, N) - V(T)‖ ≤ T² M' / (2 N ℏ)`. -/
theorem trotter_unitary_error {ℏ T M' : ℝ} (hℏ : 0 < ℏ) (hT : 0 ≤ T)
    {N : ℕ} (hN : 0 < N) {H H' : ℝ → B} (hH : Continuous H)
    (hHerm : ∀ t, IsSelfAdjoint (H t))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt H (H' t) t)
    (hbound : ∀ t ∈ Icc 0 T, ‖H' t‖ ≤ M') :
    ‖trotterUnitary ℏ H T N - dysonEvolution ℏ H T‖ ≤
      T ^ 2 * M' / (2 * (N : ℝ) * ℏ) := by
  set δt : ℝ := T / (N : ℝ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδt : 0 ≤ δt := div_nonneg hT (le_of_lt hNpos)
  have hind : ∀ k : ℕ, k ≤ N →
      ‖trotterProdAux ℏ H δt k - dysonEvolution ℏ H ((k : ℝ) * δt)‖ ≤
        (k : ℝ) * (δt ^ 2 * M' / (2 * ℏ)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      have hih := ih hk_le
      have hstep_le : ((k : ℝ) + 1) * δt ≤ T := by
        have hk1 : ((k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hk
        calc
          ((k : ℝ) + 1) * δt ≤ (N : ℝ) * (T / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hk1 hδt
          _ = T := mul_div_cancel₀ T (ne_of_gt hNpos)
      have hstep_err :
          ‖trotterStep ℏ H δt (k + 1) - stepPropagator ℏ H ((k : ℝ) * δt) δt‖ ≤
            δt ^ 2 * M' / (2 * ℏ) := by
        have harg : (k : ℝ) * δt + δt = ((k + 1 : ℕ) : ℝ) * δt := by push_cast; ring
        have h1 := one_step_trotter_error hℏ hH hHerm hderiv hbound hδt
          (mul_nonneg (Nat.cast_nonneg k) hδt) (by linarith [harg, hstep_le])
        simpa only [trotterStep_eq, harg] using h1
      have hVk : dysonEvolution ℏ H ((k : ℝ) * δt) ∈ unitary B :=
        dysonEvolution_mem_unitary ℏ hH hHerm _
      have hWprod : trotterProdAux ℏ H δt k ∈ unitary B :=
        trotterProdAux_mem_unitary ℏ hHerm δt k
      have hStepUnit : stepPropagator ℏ H ((k : ℝ) * δt) δt ∈ unitary B :=
        mul_mem (dysonEvolution_mem_unitary ℏ hH hHerm _) (Unitary.star_mem hVk)
      have hVsucc : dysonEvolution ℏ H (((k + 1 : ℕ) : ℝ) * δt) =
          stepPropagator ℏ H ((k : ℝ) * δt) δt * dysonEvolution ℏ H ((k : ℝ) * δt) := by
        have harg : (k : ℝ) * δt + δt = ((k + 1 : ℕ) : ℝ) * δt := by push_cast; ring
        simp only [stepPropagator, harg, mul_assoc, Unitary.star_mul_self_of_mem hVk, mul_one]
      have hsplit :
          trotterProdAux ℏ H δt (k + 1) - dysonEvolution ℏ H (((k + 1 : ℕ) : ℝ) * δt) =
            (trotterStep ℏ H δt (k + 1) - stepPropagator ℏ H ((k : ℝ) * δt) δt) *
              trotterProdAux ℏ H δt k +
            stepPropagator ℏ H ((k : ℝ) * δt) δt *
              (trotterProdAux ℏ H δt k - dysonEvolution ℏ H ((k : ℝ) * δt)) := by
        rw [trotterProdAux_succ, hVsucc]
        noncomm_ring
      rw [hsplit]
      calc
        ‖(trotterStep ℏ H δt (k + 1) - stepPropagator ℏ H ((k : ℝ) * δt) δt) *
            trotterProdAux ℏ H δt k +
          stepPropagator ℏ H ((k : ℝ) * δt) δt *
            (trotterProdAux ℏ H δt k - dysonEvolution ℏ H ((k : ℝ) * δt))‖
          ≤ ‖(trotterStep ℏ H δt (k + 1) - stepPropagator ℏ H ((k : ℝ) * δt) δt) *
              trotterProdAux ℏ H δt k‖ +
            ‖stepPropagator ℏ H ((k : ℝ) * δt) δt *
              (trotterProdAux ℏ H δt k - dysonEvolution ℏ H ((k : ℝ) * δt))‖ := norm_add_le _ _
        _ = ‖trotterStep ℏ H δt (k + 1) - stepPropagator ℏ H ((k : ℝ) * δt) δt‖ +
            ‖trotterProdAux ℏ H δt k - dysonEvolution ℏ H ((k : ℝ) * δt)‖ := by
          rw [CStarRing.norm_mul_mem_unitary _ hWprod,
            CStarRing.norm_mem_unitary_mul _ hStepUnit]
        _ ≤ δt ^ 2 * M' / (2 * ℏ) + (k : ℝ) * (δt ^ 2 * M' / (2 * ℏ)) := add_le_add hstep_err hih
        _ = ((k + 1 : ℕ) : ℝ) * (δt ^ 2 * M' / (2 * ℏ)) := by push_cast; ring
  have hfinal := hind N le_rfl
  have hNδt : (N : ℝ) * δt = T := mul_div_cancel₀ T (ne_of_gt hNpos)
  rw [hNδt] at hfinal
  rw [trotterUnitary_eq]
  refine hfinal.trans_eq ?_
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hℏne : ℏ ≠ 0 := ne_of_gt hℏ
  simp only [δt]
  field_simp [hNne, hℏne]

/-- Sharp Heisenberg-picture Trotterization error bound (constant `1`, strengthening the
paper's constant `6` in Theorem 2, eq. (12), `main.tex:185`). -/
theorem theorem_2_sharp {ℏ T M' : ℝ} (hℏ : 0 < ℏ) (hT : 0 ≤ T)
    {N : ℕ} (hN : 0 < N) {H H' : ℝ → B} (hH : Continuous H)
    (hHerm : ∀ t, IsSelfAdjoint (H t))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt H (H' t) t)
    (hbound : ∀ t ∈ Icc 0 T, ‖H' t‖ ≤ M') (O : B) :
    ‖star (trotterUnitary ℏ H T N) * O * trotterUnitary ℏ H T N -
        star (dysonEvolution ℏ H T) * O * dysonEvolution ℏ H T‖ ≤
      T ^ 2 / ((N : ℝ) * ℏ) * ‖O‖ * M' := by
  have hW : trotterUnitary ℏ H T N ∈ unitary B := trotterUnitary_mem_unitary ℏ hHerm T N
  have hV : dysonEvolution ℏ H T ∈ unitary B := dysonEvolution_mem_unitary ℏ hH hHerm T
  have hU := trotter_unitary_error hℏ hT hN hH hHerm hderiv hbound
  calc
    ‖star (trotterUnitary ℏ H T N) * O * trotterUnitary ℏ H T N -
        star (dysonEvolution ℏ H T) * O * dysonEvolution ℏ H T‖
      ≤ 2 * ‖O‖ * ‖trotterUnitary ℏ H T N - dysonEvolution ℏ H T‖ := norm_conj_sub_conj_le hW hV O
    _ ≤ 2 * ‖O‖ * (T ^ 2 * M' / (2 * (N : ℝ) * ℏ)) := by gcongr
    _ = T ^ 2 / ((N : ℝ) * ℏ) * ‖O‖ * M' := by
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
      have hℏne : ℏ ≠ 0 := ne_of_gt hℏ
      field_simp [hNne, hℏne]

/-- **Theorem 2** (`main.tex:178-191`, eqs. (11)–(13)):
For a continuously differentiable bounded-norm time-dependent Hermitian Hamiltonian `H(t)` on
`[0, T]` and any observable `O`, there exists `t* ∈ [0, T]` maximizing `‖H'(t)‖` on `[0, T]`,
and the `N`-step Trotter approximation `W(T, N)` satisfies
`‖W†(T, N) O W(T, N) - V†(T) O V(T)‖ ≤ (6 T² / (N ℏ)) ‖O‖ ‖H'(t*)‖`. -/
theorem theorem_2 {ℏ T : ℝ} (hℏ : 0 < ℏ) (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N)
    {H H' : ℝ → B} (hH : Continuous H) (hHerm : ∀ t, IsSelfAdjoint (H t))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt H (H' t) t)
    (hH'_cont : ContinuousOn H' (Icc 0 T)) (O : B) :
    ∃ t_star ∈ Icc 0 T,
      IsMaxOn (fun t ↦ ‖H' t‖) (Icc 0 T) t_star ∧
      ‖star (trotterUnitary ℏ H T N) * O * trotterUnitary ℏ H T N -
          star (dysonEvolution ℏ H T) * O * dysonEvolution ℏ H T‖ ≤
        6 * T ^ 2 / ((N : ℝ) * ℏ) * ‖O‖ * ‖H' t_star‖ := by
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr hT⟩
  obtain ⟨t_star, ht_mem, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne hH'_cont.norm
  refine ⟨t_star, ht_mem, ht_max, ?_⟩
  have hsharp := theorem_2_sharp hℏ hT hN hH hHerm hderiv (fun t ht ↦ ht_max ht) O
  have hnonneg : 0 ≤ T ^ 2 / ((N : ℝ) * ℏ) * ‖O‖ * ‖H' t_star‖ := by positivity
  calc
    ‖star (trotterUnitary ℏ H T N) * O * trotterUnitary ℏ H T N -
        star (dysonEvolution ℏ H T) * O * dysonEvolution ℏ H T‖
      ≤ T ^ 2 / ((N : ℝ) * ℏ) * ‖O‖ * ‖H' t_star‖ := hsharp
    _ ≤ 6 * (T ^ 2 / ((N : ℝ) * ℏ) * ‖O‖ * ‖H' t_star‖) := by linarith
    _ = 6 * T ^ 2 / ((N : ℝ) * ℏ) * ‖O‖ * ‖H' t_star‖ := by ring

end Trotterization

/-! ### Section 4.2: Schrödinger Differential Equations for Unitary and State Evolution -/

section SchrodingerODE

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Section 4.2, eq. (14) (unitary ODE, `main.tex:201`)**:
For `ℏ ≠ 0` and continuous `H : ℝ → QubitOp V`, a path `U : ℝ → QubitOp V` satisfies
`U(0) = 1` and `i ℏ dU/dt = H(t) U(t)` for all `t` if and only if `U = dysonEvolution ℏ H`. -/
theorem schrodinger_unitary_ode_iff {ℏ : ℝ} (hℏ : ℏ ≠ 0) {H : ℝ → QubitOp V}
    (hH : Continuous H) (U : ℝ → QubitOp V) :
    (U 0 = 1 ∧ ∀ t, HasDerivAt (fun s ↦ (Complex.I * (ℏ : ℂ)) • U s) (H t * U t) t) ↔
      U = dysonEvolution ℏ H := by
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hinv : (-(Complex.I / (ℏ : ℂ))) * (Complex.I * (ℏ : ℂ)) = 1 := by
    field_simp [hℏC]
    simp [Complex.I_sq]
  constructor
  · rintro ⟨hU0, hUderiv⟩
    funext t
    have hd : ∀ s, HasDerivAt U (schrodingerGenerator ℏ H s * U s) s := by
      intro s
      have h1 := (hUderiv s).const_smul (-(Complex.I / (ℏ : ℂ)))
      have hfn : (-(Complex.I / (ℏ : ℂ))) • (fun r ↦ (Complex.I * (ℏ : ℂ)) • U r) = U := by
        funext r; simp only [Pi.smul_apply, smul_smul, hinv, one_smul]
      rw [hfn] at h1
      simpa only [schrodingerGenerator_eq, smul_mul_assoc] using h1
    have h := eq_dysonEvolution_mul ℏ hH hd t
    simpa [hU0] using h
  · rintro rfl
    exact ⟨dysonEvolution_zero ℏ H, fun t ↦ hasDerivAt_dysonEvolution_scaled hℏ hH t⟩

/-- **Section 4.2, eq. (14) (state ODE, `main.tex:199-200`)**:
For `ℏ ≠ 0` and continuous `H : ℝ → QubitOp V`, a state trajectory `ψ : ℝ → QubitSpace V`
satisfies `i ℏ d|ψ(t)⟩/dt = H(t) |ψ(t)⟩` for all `t` if and only if
`ψ(t) = dysonEvolution ℏ H t (ψ 0)` for all `t`. -/
theorem schrodinger_state_ode_iff {ℏ : ℝ} (hℏ : ℏ ≠ 0) {H : ℝ → QubitOp V}
    (hH : Continuous H) (ψ : ℝ → QubitSpace V) :
    (∀ t, HasDerivAt (fun s ↦ (Complex.I * (ℏ : ℂ)) • ψ s) (H t (ψ t)) t) ↔
      ∀ t, ψ t = dysonEvolution ℏ H t (ψ 0) := by
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hinv : (-(Complex.I / (ℏ : ℂ))) * (Complex.I * (ℏ : ℂ)) = 1 := by
    field_simp [hℏC]
    simp [Complex.I_sq]
  let M : ℝ → QubitSpace V →L[ℝ] QubitSpace V :=
    fun t ↦ (schrodingerGenerator ℏ H t).restrictScalars ℝ
  have hM : Continuous M := by
    let restrictCLM : QubitOp V →L[ℝ] (QubitSpace V →L[ℝ] QubitSpace V) :=
      { toLinearMap :=
          { toFun := fun A ↦ A.restrictScalars ℝ
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        cont := ContinuousLinearMap.continuous_restrictScalars ℝ }
    exact restrictCLM.continuous.comp (continuous_schrodingerGenerator ℏ hH)
  let evalCLM (x : QubitSpace V) : QubitOp V →L[ℝ] QubitSpace V :=
    (ContinuousLinearMap.apply ℂ (QubitSpace V) x).restrictScalars ℝ
  have hM_dyson (t : ℝ) (x : QubitSpace V) :
      TauCeti.dysonSeriesLeft M t x = dysonEvolution ℏ H t x := by
    have h1 : ∀ s, HasDerivAt (fun r ↦ dysonEvolution ℏ H r x)
        (M s (dysonEvolution ℏ H s x)) s := fun s ↦ by
      have hd := (evalCLM x).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_dysonEvolution ℏ hH s)
      exact hd.congr_deriv rfl
    have h2 := TauCeti.eq_dysonSeriesLeft_apply hM h1 t
    simpa [dysonEvolution_zero] using h2.symm
  constructor
  · intro hψ t
    have hd : ∀ s, HasDerivAt ψ (M s (ψ s)) s := by
      intro s
      have h1 := (hψ s).const_smul (-(Complex.I / (ℏ : ℂ)))
      have hfn : (-(Complex.I / (ℏ : ℂ))) • (fun r ↦ (Complex.I * (ℏ : ℂ)) • ψ r) = ψ := by
        funext r; simp only [Pi.smul_apply, smul_smul, hinv, one_smul]
      rw [hfn] at h1
      convert h1 using 1
      change (schrodingerGenerator ℏ H s) (ψ s) = _
      rw [schrodingerGenerator_eq]
      rfl
    rw [TauCeti.eq_dysonSeriesLeft_apply hM hd t, hM_dyson]
  · intro hψ t
    have h1 : HasDerivAt (fun s ↦ (Complex.I * (ℏ : ℂ)) • dysonEvolution ℏ H s (ψ 0))
        ((H t * dysonEvolution ℏ H t) (ψ 0)) t := by
      have h2 := (evalCLM (ψ 0)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_dysonEvolution_scaled hℏ hH t)
      convert h2 using 1
      · funext s; rfl
      · rfl
    have hfn : (fun s ↦ (Complex.I * (ℏ : ℂ)) • ψ s) =
        fun s ↦ (Complex.I * (ℏ : ℂ)) • dysonEvolution ℏ H s (ψ 0) := by
      funext s; rw [hψ s]
    rw [hfn, hψ t]
    exact h1

end SchrodingerODE

end Papers.arxiv_2301_11420
