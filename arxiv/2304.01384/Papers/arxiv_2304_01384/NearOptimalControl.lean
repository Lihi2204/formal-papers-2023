module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01384.NearOptimalMollified

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Self-Interacting Markov Chains: Piecewise-Constant Near-Optimal Control

This module formalizes Section 5 Subsection 5.4 (Step 3,
`\eqref{eq:1208}`–`\eqref{eq:219}`, `main.tex`, lines 1478–1596) of Amarjit Budhiraja, Adam
Waterbury, and Pavlos Zoubouloglou, *Large deviations for empirical measures of self-interacting
Markov chains* (`arXiv:2304.01384`). All results hold under standard Lean axioms.

## Main declarations and source correspondence

- Subsection 5.4, Step 3 (`\label{sec:piecewiseconstant}`, `\eqref{eq:1208}`–`\eqref{eq:219}`,
  `main.tex`, lines 1478–1596): `piecewiseConstantStepGrid`, `PiecewiseConstantNearOptimalControl`,
  `exists_piecewiseConstant_nearOptimal_control`,
  `exists_piecewiseConstant_nearOptimal_control_counterexampleKernel`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Step 3: Piecewise Constant Discretization -/

/-- Step-index grid value $\alpha_\kappa(t) = \lfloor t / \kappa \rfloor \kappa$ on $[0, T]$ from
Section 5.4 (`main.tex:1520`). -/
noncomputable def piecewiseConstantStepGrid (κ t : ℝ) : ℝ :=
  (⌊t * κ⁻¹⌋ : ℝ) * κ

theorem piecewiseConstantStepGrid_nonneg {κ t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) :
    0 ≤ piecewiseConstantStepGrid κ t := by
  dsimp only [piecewiseConstantStepGrid]
  exact mul_nonneg (Int.cast_nonneg_iff.mpr (Int.floor_nonneg.mpr (mul_nonneg ht
    (inv_nonneg.mpr hκ.le)))) hκ.le

theorem abs_sub_piecewiseConstantStepGrid_le {κ t : ℝ} (hκ : 0 < κ) :
    |t - piecewiseConstantStepGrid κ t| ≤ κ := by
  dsimp only [piecewiseConstantStepGrid]
  have h1 : (⌊t * κ⁻¹⌋ : ℝ) ≤ t * κ⁻¹ := Int.floor_le _
  have h2 : t * κ⁻¹ < (⌊t * κ⁻¹⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hle1 : (⌊t * κ⁻¹⌋ : ℝ) * κ ≤ t := by
    calc (⌊t * κ⁻¹⌋ : ℝ) * κ ≤ (t * κ⁻¹) * κ := mul_le_mul_of_nonneg_right h1 hκ.le
      _ = t := inv_mul_cancel_right₀ hκ.ne' t
  have hle2 : t - (⌊t * κ⁻¹⌋ : ℝ) * κ ≤ κ := by
    have := mul_le_mul_of_nonneg_right h2.le hκ.le
    rw [add_mul, one_mul, inv_mul_cancel_right₀ hκ.ne'] at this
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hle1)]; exact hle2

/-- Bundled piecewise-constant near-optimal control $(\hat\eta^3, \hat M^3)$ and auxiliary
data constructed in Section 5 Step 3 (`\label{sec:piecewiseconstant}`, `main.tex:1478-1596`). -/
structure PiecewiseConstantNearOptimalControl {S : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    (A : Matrix S S ℝ) (F : ProbabilityMeasure S → ℝ) (ε : ℝ) where
  /-- Lower positivity constant $\delta_0^A > 0$ from `HasCommunicationStructure`. -/
  δ₀_A : ℝ
  /-- Time horizon $T \ge 1$ chosen so exponential tail errors are at most $\varepsilon$. -/
  T : ℝ
  /-- Uniform step size $\kappa_3 > 0$ of the piecewise-constant discretization grid. -/
  κ₃ : ℝ
  /-- Number of complete grid blocks $\lfloor T / \kappa_3 \rfloor$. -/
  l₀ : ℕ
  /-- Uniform lower bound $\delta \in (0, 1/4]$ on nondegenerate couplings along $A_+$. -/
  δ : ℝ
  /-- Uniform lower bound $\delta_0^{M^1} \in (0, 1/16]$ on coordinates of the initial segment. -/
  δ₀_M1 : ℝ
  /-- Terminal nondegenerate starting measure $q = M^1(T)$ for the reversed trajectory. -/
  q : ProbabilityMeasure S
  /-- Irreducible stochastic kernel $Q$ whose unique stationary distribution is $q$. -/
  Q : Matrix S S ℝ
  /-- Piecewise-constant near-optimal time-reversed control $\hat\eta^3(s)$. -/
  η3 : ℝ → ProbabilityMeasure (S × S)
  /-- Induced near-optimal time-reversed probability trajectory $\hat M^3(s)$. -/
  M3 : ℝ → ProbabilityMeasure S
  hδ₀A_pos : 0 < δ₀_A
  hG_low : ∀ x y : S, (x, y) ∈ posSupport A → ∀ m : ProbabilityMeasure S,
    δ₀_A * minProbMass m ≤ G m x y
  hT_ge1 : 1 ≤ T
  hκ₃_pos : 0 < κ₃
  hl₀_def : l₀ = Nat.floor (T * κ₃⁻¹)
  hδ_pos : 0 < δ
  hδ_le : δ ≤ 1 / 4
  hδA_le : δ * δ₀_A ≤ 1 / 2
  hδM_pos : 0 < δ₀_M1
  hδM_le : δ₀_M1 ≤ 1 / 16
  hT_bnd1 : Real.exp (-T + 1) * |Real.log (δ * δ₀_A / 8)| ≤ ε
  hT_bnd2 : Real.exp (-T + 1) * |Real.log δ₀_M1| ≤ ε
  hη3_m : Measurable η3
  hM3_c : Continuous M3
  hη3_bal : ∀ s : ℝ, fstProb (η3 s) = sndProb (η3 s)
  hη3_low : ∀ s : ℝ, ∀ p ∈ posSupport A, δ ≤ probMass (η3 s) p
  hη3_supp : ∀ s : ℝ, ∀ p ∉ posSupport A, probMass (η3 s) p = 0
  hη3_const_block : ∀ j : ℕ, j < l₀ → ∀ s ∈ Set.Ico ((j : ℝ) * κ₃) (((j : ℝ) + 1) * κ₃),
    η3 s = η3 ((j : ℝ) * κ₃)
  hη3_const_tail : ∀ s ∈ Set.Icc ((l₀ : ℝ) * κ₃) T, η3 s = η3 ((l₀ : ℝ) * κ₃)
  hM3_low : ∀ s : ℝ, ∀ x : S, δ / 4 ≤ probMass (M3 s) x
  hM3_zero : M3 0 = q
  hM3_eq : ∀ t : ℝ, 0 ≤ t → ∀ x : S,
    probMass (M3 t) x = probMass q x +
      (∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η3 s)) x) -
      ∫ s in Set.Icc (0 : ℝ) t, probMass (M3 s) x
  hM3_lip : ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → l1Dist (M3 s) (M3 t) ≤ 2 * |s - t|
  hcost_le : F (M3 T) + Real.exp (-T) * ∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
    (klDiv (η3 s : Measure (S × S))
      (semiDirectProb (fstProb (η3 s)) (G (M3 s)) (hG _) : Measure (S × S))).toReal ≤
    (laplaceDual (simcRate G hG A) F).toReal + (6 + 2 * (Fintype.card S : ℝ)) * ε
  hQ_stoch : IsStochasticMatrix Q
  hQ_irr : Q.IsIrreducible
  hQ_zero : ∀ x y : S, Q x y = 0 ↔ (x, y) ∉ posSupport A
  hQ_low : ∀ x y : S, (x, y) ∈ posSupport A → δ ≤ Q x y
  hQ_stat : IsStationaryMeasure Q (probMass q)
  hQ_uniq : ∀ μ : ProbabilityMeasure S, IsStationaryMeasure Q (probMass μ) → μ = q

section PiecewiseConstantDiscretization

variable {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

private noncomputable def step3Eta (T κ₃ : ℝ) (η2 : ℝ → ProbabilityMeasure (S × S))
    (s : ℝ) : ProbabilityMeasure (S × S) :=
  let l₀ : ℕ := Nat.floor (T * κ₃⁻¹)
  if s < 0 then η2 0 else
    if s < (l₀ : ℝ) * κ₃ then η2 (piecewiseConstantStepGrid κ₃ s)
    else η2 ((l₀ : ℝ) * κ₃)

omit [Nonempty S] in
private theorem step3Eta_properties {T κ₃ C₁ : ℝ} (hT_pos : 0 < T) (hκ₃_pos : 0 < κ₃)
    (hC₁_pos : 0 < C₁) {η2 : ℝ → ProbabilityMeasure (S × S)}
    (hη2_lip : ∀ s t : ℝ, l1Dist (η2 s) (η2 t) ≤ C₁ * |s - t|) :
    let l₀ : ℕ := Nat.floor (T * κ₃⁻¹)
    let η3 := step3Eta T κ₃ η2
    Measurable η3 ∧
      (∀ j : ℕ, j < l₀ → ∀ s ∈ Set.Ico ((j : ℝ) * κ₃) (((j : ℝ) + 1) * κ₃),
        η3 s = η3 ((j : ℝ) * κ₃)) ∧
      (∀ s ∈ Set.Icc ((l₀ : ℝ) * κ₃) T, η3 s = η3 ((l₀ : ℝ) * κ₃)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T, l1Dist (η3 s) (η2 s) ≤ C₁ * κ₃) := by
  intro l₀ η3
  have hη2_c : Continuous η2 := by
    rw [continuous_iff_continuousAt]; intro s; rw [ContinuousAt, tendsto_iff_l1Dist_tendsto_zero]
    refine squeeze_zero (g := fun t : ℝ ↦ C₁ * |t - s|) (fun _ ↦ l1Dist_nonneg _ _)
      (fun t ↦ hη2_lip t s) ?_
    have hsub : Tendsto (fun t : ℝ ↦ |t - s|) (𝓝 s) (𝓝 |s - s|) :=
      ((continuous_id.sub continuous_const).abs.continuousAt (x := s)).tendsto
    simpa [sub_self, abs_zero, mul_zero] using hsub.const_mul C₁
  have hgrid_m : Measurable (piecewiseConstantStepGrid κ₃) := by
    change Measurable (fun t : ℝ ↦ (⌊t * κ₃⁻¹⌋ : ℝ) * κ₃)
    exact ((Measurable.of_discrete (f := Int.cast (R := ℝ))).comp
      ((Monotone.measurable fun _ _ h ↦ Int.floor_mono h).comp
        (measurable_id.mul measurable_const))).mul measurable_const
  have hη3_m : Measurable η3 := measurable_iff_forall_probMass.mpr fun p ↦ by
    have hfun : (fun s : ℝ ↦ probMass (η3 s) p) = fun s : ℝ ↦
        if s < 0 then probMass (η2 0) p
        else if s < (l₀ : ℝ) * κ₃ then probMass (η2 (piecewiseConstantStepGrid κ₃ s)) p
        else probMass (η2 ((l₀ : ℝ) * κ₃)) p := funext fun s ↦ by
      dsimp only [η3, step3Eta]; split_ifs <;> rfl
    rw [hfun]
    refine Measurable.ite measurableSet_Iio measurable_const ?_
    refine Measurable.ite measurableSet_Iio ?_ measurable_const
    exact ((continuous_probMass p).comp hη2_c).measurable.comp hgrid_m
  have hgrid_eq : ∀ s : ℝ, 0 ≤ s → s ≤ T →
      η3 s = η2 (piecewiseConstantStepGrid κ₃ s) := fun s hs0 hsT ↦ by
    have hfl_nn : 0 ≤ T * κ₃⁻¹ := mul_nonneg hT_pos.le (inv_nonneg.mpr hκ₃_pos.le)
    have hl₀_eq : (l₀ : ℤ) = ⌊T * κ₃⁻¹⌋ := Int.floor_eq_iff.mpr ⟨by
      rw [Int.cast_natCast]; exact Nat.floor_le hfl_nn, by
      rw [Int.cast_natCast]; exact Nat.lt_floor_add_one _⟩ |>.symm
    dsimp only [η3, step3Eta]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd hs0 (not_le.mpr h))]
    split_ifs with hsl
    · rfl
    · push Not at hsl
      have hs_eq_floor : ⌊s * κ₃⁻¹⌋ = (l₀ : ℤ) := by
        apply le_antisymm
        · exact (Int.floor_le_floor
            (mul_le_mul_of_nonneg_right hsT (inv_nonneg.mpr hκ₃_pos.le))).trans hl₀_eq.symm.le
        · exact Int.le_floor.mpr (by
            have hle' : (l₀ : ℝ) ≤ s * κ₃⁻¹ := calc
              (l₀ : ℝ) = (l₀ : ℝ) * κ₃ * κ₃⁻¹ := (mul_inv_cancel_right₀ hκ₃_pos.ne' _).symm
              _ ≤ s * κ₃⁻¹ := mul_le_mul_of_nonneg_right hsl (inv_nonneg.mpr hκ₃_pos.le)
            exact_mod_cast hle')
      dsimp only [piecewiseConstantStepGrid]; rw [hs_eq_floor, Int.cast_natCast]
  have hη3_const_block : ∀ j : ℕ, j < l₀ →
      ∀ s ∈ Set.Ico ((j : ℝ) * κ₃) (((j : ℝ) + 1) * κ₃), η3 s = η3 ((j : ℝ) * κ₃) := by
    intro j hj s hs
    have hs0 : 0 ≤ s := le_trans (mul_nonneg (Nat.cast_nonneg j) hκ₃_pos.le) hs.1
    have hj_lt : (j : ℝ) * κ₃ < (l₀ : ℝ) * κ₃ :=
      mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hj) hκ₃_pos
    have hs_lt : s < (l₀ : ℝ) * κ₃ := hs.2.trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hκ₃_pos.le)
    have hfl_s : ⌊s * κ₃⁻¹⌋ = (j : ℤ) := Int.floor_eq_iff.mpr ⟨by
      rw [Int.cast_natCast]; exact (le_mul_inv_iff₀ hκ₃_pos).mpr hs.1, by
      rw [Int.cast_natCast]; exact (mul_inv_lt_iff₀ hκ₃_pos).mpr hs.2⟩
    have hfl_j : ⌊((j : ℝ) * κ₃) * κ₃⁻¹⌋ = (j : ℤ) := Int.floor_eq_iff.mpr ⟨by
      rw [mul_inv_cancel_right₀ hκ₃_pos.ne', Int.cast_natCast], by
      rw [mul_inv_cancel_right₀ hκ₃_pos.ne', Int.cast_natCast]; linarith⟩
    dsimp only [η3, step3Eta]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd hs0 (not_le.mpr h)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hs_lt h),
      ite_eq_right_iff.mpr (fun h ↦ absurd (mul_nonneg (Nat.cast_nonneg j) hκ₃_pos.le)
        (not_le.mpr h)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hj_lt h)]
    dsimp only [piecewiseConstantStepGrid]; rw [hfl_s, hfl_j]
  have hη3_const_tail : ∀ s ∈ Set.Icc ((l₀ : ℝ) * κ₃) T, η3 s = η3 ((l₀ : ℝ) * κ₃) := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans (mul_nonneg (Nat.cast_nonneg l₀) hκ₃_pos.le) hs.1
    dsimp only [η3, step3Eta]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd hs0 (not_le.mpr h)),
      ite_eq_right_iff.mpr (fun h ↦ absurd hs.1 (not_le.mpr h)),
      ite_eq_right_iff.mpr (fun h ↦ absurd (mul_nonneg (Nat.cast_nonneg l₀) hκ₃_pos.le)
        (not_le.mpr h)),
      ite_eq_right_iff.mpr (fun h ↦ absurd le_rfl (not_le.mpr h))]
  have hη3_dist : ∀ s ∈ Set.Icc (0 : ℝ) T, l1Dist (η3 s) (η2 s) ≤ C₁ * κ₃ := fun s hs ↦ by
    rw [hgrid_eq s hs.1 hs.2, l1Dist_comm]
    exact (hη2_lip s (piecewiseConstantStepGrid κ₃ s)).trans
      (mul_le_mul_of_nonneg_left (abs_sub_piecewiseConstantStepGrid_le hκ₃_pos) hC₁_pos.le)
  exact ⟨hη3_m, hη3_const_block, hη3_const_tail, hη3_dist⟩

private theorem step3_ode_diff_low {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ} (hComm : HasCommunicationStructure G A)
    {T κ₃ C₁ δ : ℝ} (hT_pos : 0 < T) (hκ₃_pos : 0 < κ₃) (hC₁_pos : 0 < C₁) (hδ_pos : 0 < δ)
    {q : ProbabilityMeasure S} {η2 η3 : ℝ → ProbabilityMeasure (S × S)}
    {M2 : ℝ → ProbabilityMeasure S} (hη2_m : Measurable η2) (hM2_c : Continuous M2)
    (hη3_m : Measurable η3)
    (hM2_low : ∀ s : ℝ, ∀ x : S, δ / 2 ≤ probMass (M2 s) x)
    (hM2_zero : M2 0 = q)
    (hM2_eq : ∀ t : ℝ, 0 ≤ t → ∀ x : S, probMass (M2 t) x = probMass q x +
      (∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η2 s)) x) -
      ∫ s in Set.Icc (0 : ℝ) t, probMass (M2 s) x)
    (hη3_low : ∀ s : ℝ, ∀ p ∈ posSupport A, δ ≤ probMass (η3 s) p)
    (hη3_dist : ∀ s ∈ Set.Icc (0 : ℝ) T, l1Dist (η3 s) (η2 s) ≤ C₁ * κ₃) :
    let M3 : ℝ → ProbabilityMeasure S := timeRevODESolution q η3 hη3_m
    (∀ t ∈ Set.Icc (0 : ℝ) T, l1Dist (M3 t) (M2 t) ≤ C₁ * κ₃ * T * Real.exp T) ∧
      (C₁ * κ₃ * T * Real.exp T ≤ δ / 4 → ∀ s : ℝ, ∀ x : S, δ / 4 ≤ probMass (M3 s) x) := by
  intro M3
  have hM3_c : Continuous M3 := continuous_timeRevODESolution q η3 hη3_m
  have hM3_zero : M3 0 = q := timeRevODESolution_zero q η3 hη3_m
  have hM3_eq : ∀ t : ℝ, 0 ≤ t → ∀ x : S, probMass (M3 t) x = probMass q x +
      (∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η3 s)) x) -
      ∫ s in Set.Icc (0 : ℝ) t, probMass (M3 s) x := fun t ht x ↦
    timeRevODESolution_integral_eq q η3 hη3_m ht x
  have hM3_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, l1Dist (M3 t) (M2 t) ≤ C₁ * κ₃ * T * Real.exp T := by
    refine l1Dist_timeRevODE_le_of_forcing_bound hT_pos.le (by positivity)
      (fun x ↦ ((continuous_probMass x).comp hM3_c).continuousOn)
      (fun x ↦ ((continuous_probMass x).comp hM2_c).continuousOn)
      (fun t ht x ↦ hM3_eq t ht.1 x) (fun t ht x ↦ hM2_eq t ht.1 x) fun t ht ↦ ?_
    have hi3 : ∀ x : S, IntegrableOn (fun s ↦ probMass (fstProb (η3 s)) x) (Set.Icc 0 t) :=
      fun x ↦ integrableOn_Icc_probMass (measurable_fstProb.comp hη3_m) x 0 t
    have hi2 : ∀ x : S, IntegrableOn (fun s ↦ probMass (fstProb (η2 s)) x) (Set.Icc 0 t) :=
      fun x ↦ integrableOn_Icc_probMass (measurable_fstProb.comp hη2_m) x 0 t
    have hl1_fst_int : IntegrableOn (fun s ↦ l1Dist (fstProb (η3 s)) (fstProb (η2 s)))
        (Set.Icc 0 t) := by
      simp_rw [l1Dist_eq_sum]
      exact integrable_finsetSum Finset.univ fun x _ ↦ ((hi3 x).sub (hi2 x)).abs
    have hl1_η_m : Measurable (fun s ↦ l1Dist (η3 s) (η2 s)) := by
      simp_rw [l1Dist_eq_sum]
      exact Finset.measurable_sum Finset.univ fun p _ ↦
        continuous_abs.measurable.comp
          (((measurable_iff_forall_probMass.mp hη3_m) p).sub
            ((measurable_iff_forall_probMass.mp hη2_m) p))
    have hl1_η_int : IntegrableOn (fun s ↦ l1Dist (η3 s) (η2 s)) (Set.Icc 0 t) :=
      integrableOn_Icc_of_measurable_bounded hl1_η_m (C := 2) fun _ _ ↦ by
        rw [abs_of_nonneg (l1Dist_nonneg _ _)]; exact l1Dist_le_two _ _
    calc ∑ x : S, |(∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η3 s)) x) -
            ∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η2 s)) x|
        = ∑ x : S, |∫ s in Set.Icc (0 : ℝ) t,
            (probMass (fstProb (η3 s)) x - probMass (fstProb (η2 s)) x)| :=
          Finset.sum_congr rfl fun x _ ↦ by rw [← integral_sub (hi3 x) (hi2 x)]
      _ ≤ ∑ x : S, ∫ s in Set.Icc (0 : ℝ) t,
            |probMass (fstProb (η3 s)) x - probMass (fstProb (η2 s)) x| :=
          Finset.sum_le_sum fun x _ ↦ by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun s ↦ probMass (fstProb (η3 s)) x - probMass (fstProb (η2 s)) x)
              (μ := volume.restrict (Set.Icc 0 t))
      _ = ∫ s in Set.Icc (0 : ℝ) t, l1Dist (fstProb (η3 s)) (fstProb (η2 s)) := by
          have hsum_eq : ∑ x : S, ∫ s in Set.Icc (0 : ℝ) t,
                |probMass (fstProb (η3 s)) x - probMass (fstProb (η2 s)) x| =
              ∫ s in Set.Icc (0 : ℝ) t, ∑ x : S,
                |probMass (fstProb (η3 s)) x - probMass (fstProb (η2 s)) x| :=
            (integral_finset_sum_prob (μ := volume.restrict (Set.Icc 0 t)) Finset.univ
              fun x _ ↦ ((hi3 x).sub (hi2 x)).abs).symm
          rw [hsum_eq]
          exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ (l1Dist_eq_sum _ _).symm
      _ ≤ ∫ s in Set.Icc (0 : ℝ) t, l1Dist (η3 s) (η2 s) :=
          setIntegral_mono_on hl1_fst_int hl1_η_int measurableSet_Icc
            fun s _ ↦ l1Dist_fstProb_le _ _
      _ ≤ ∫ _s in Set.Icc (0 : ℝ) t, C₁ * κ₃ :=
          setIntegral_mono_on hl1_η_int (continuousOn_const.integrableOn_Icc (μ := volume))
            measurableSet_Icc fun s hs ↦ hη3_dist s ⟨hs.1, hs.2.trans ht.2⟩
      _ ≤ C₁ * κ₃ * T := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le ht.1, sub_zero, mul_comm]
          exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  refine ⟨hM3_diff, fun hκ₃_δ s x ↦ ?_⟩
  by_cases hs0 : s ≤ 0
  · have h0 : M3 s = q := timeRevODESolution_of_nonpos q η3 hη3_m hs0
    rw [h0]; exact (by linarith : δ / 4 ≤ δ / 2).trans (hM2_zero ▸ hM2_low 0 x)
  · push Not at hs0
    by_cases hsT : s ≤ T
    · have hdiff := (abs_probMass_sub_le_l1Dist (M3 s) (M2 s) x).trans (hM3_diff s ⟨hs0.le, hsT⟩)
      linarith [hM2_low s x, (abs_le.mp hdiff).1, hκ₃_δ]
    · push Not at hsT
      have hstep : probMass (M3 s) x = Real.exp (-s) * (probMass q x +
          ∫ u in Set.Icc (0 : ℝ) s, Real.exp u * probMass (fstProb (η3 u)) x) :=
        probMass_timeRevODESolution q η3 hη3_m hs0.le x
      have hlow_η : ∀ u : ℝ, δ ≤ probMass (fstProb (η3 u)) x := fun u ↦ by
        obtain ⟨y, hy⟩ : ∃ y : S, (x, y) ∈ posSupport A := by
          by_contra hall; push Not at hall
          have hs_zero : ∑ y : S, G q x y = 0 := Finset.sum_eq_zero fun y _ ↦
            hComm.2.2.1.2 x y (hComm.1.notMem_posSupport_iff.mp (hall y)) q
          linarith [(hG q).row_sum x, hs_zero]
        rw [probMass_fstProb]
        exact (hη3_low u (x, y) hy).trans
          (Finset.single_le_sum (fun z _ ↦ probMass_nonneg (η3 u) (x, z)) (Finset.mem_univ y))
      have hint_ge : δ * (Real.exp s - 1) ≤
          ∫ u in Set.Icc (0 : ℝ) s, Real.exp u * probMass (fstProb (η3 u)) x := by
        have hint_m : IntegrableOn (fun u ↦ Real.exp u * δ) (Set.Icc (0 : ℝ) s) :=
          (Real.continuous_exp.continuousOn.mul continuousOn_const).integrableOn_Icc (μ := volume)
        have hint_r : IntegrableOn (fun u ↦ Real.exp u * probMass (fstProb (η3 u)) x)
            (Set.Icc (0 : ℝ) s) :=
          integrableOn_Icc_of_measurable_bounded
            (Real.continuous_exp.measurable.mul
              ((measurable_iff_forall_probMass.mp (measurable_fstProb.comp hη3_m)) x))
            (C := Real.exp s) fun u hu ↦ by
              change |Real.exp u * probMass (fstProb (η3 u)) x| ≤ Real.exp s
              rw [abs_mul, abs_of_pos (Real.exp_pos u), abs_of_nonneg (probMass_nonneg _ x)]
              exact (mul_le_of_le_one_right (Real.exp_pos u).le (probMass_le_one _ x)).trans
                (Real.exp_le_exp.mpr hu.2)
        have hmono := setIntegral_mono_on hint_m hint_r measurableSet_Icc fun u _ ↦
          mul_le_mul_of_nonneg_left (hlow_η u) (Real.exp_pos u).le
        rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hs0.le, integral_exp, Real.exp_zero] at hmono
        linarith
      have hq_ge : δ / 2 ≤ probMass q x := hM2_zero ▸ hM2_low 0 x
      have hint_half : (δ / 2) * (Real.exp s - 1) ≤ δ * (Real.exp s - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (Real.one_le_exp hs0.le))
      rw [hstep]
      have hmul : Real.exp (-s) * (δ / 2 + (δ / 2) * (Real.exp s - 1)) = δ / 2 := by
        rw [show δ / 2 + (δ / 2) * (Real.exp s - 1) = (δ / 2) * Real.exp s by ring, mul_left_comm,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      calc δ / 4 ≤ δ / 2 := by linarith
        _ = Real.exp (-s) * (δ / 2 + (δ / 2) * (Real.exp s - 1)) := hmul.symm
        _ ≤ Real.exp (-s) * (probMass q x +
              ∫ u in Set.Icc (0 : ℝ) s, Real.exp u * probMass (fstProb (η3 u)) x) :=
            mul_le_mul_of_nonneg_left (add_le_add hq_ge (hint_half.trans hint_ge))
              (Real.exp_pos _).le

private theorem klDiv_piecewise_diff_le {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ} {L_G : ℝ}
    (hLipG : HasKernelLipschitz G L_G) (hLG_pos : 0 < L_G)
    {T κ₃ C₁ δ δ₀_A ε : ℝ} (hκ₃_pos : 0 < κ₃)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hδ₀A_pos : 0 < δ₀_A) (hδA_le : δ * δ₀_A ≤ 1 / 2)
    (hG_low : ∀ x y : S, (x, y) ∈ posSupport A → ∀ m : ProbabilityMeasure S,
      δ₀_A * minProbMass m ≤ G m x y)
    (hκ₃_c₁ : C₁ * κ₃ * T * Real.exp T ≤ ε / (4 * (4 / (δ ^ 2 * δ₀_A))))
    {η2 η3 : ℝ → ProbabilityMeasure (S × S)} {M2 M3 : ℝ → ProbabilityMeasure S}
    (hη2_low : ∀ s : ℝ, ∀ p ∈ posSupport A, δ ≤ probMass (η2 s) p)
    (hη2_supp : ∀ s : ℝ, ∀ p ∉ posSupport A, probMass (η2 s) p = 0)
    (hη3_low : ∀ s : ℝ, ∀ p ∈ posSupport A, δ ≤ probMass (η3 s) p)
    (hη3_supp : ∀ s : ℝ, ∀ p ∉ posSupport A, probMass (η3 s) p = 0)
    (hM2_low : ∀ s : ℝ, ∀ x : S, δ / 2 ≤ probMass (M2 s) x)
    (hM2_lip : ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → l1Dist (M2 s) (M2 t) ≤ 2 * |s - t|)
    (hM3_low : ∀ s : ℝ, ∀ x : S, δ / 4 ≤ probMass (M3 s) x)
    (hη3_dist : ∀ s ∈ Set.Icc (0 : ℝ) T, l1Dist (η3 s) (η2 s) ≤ C₁ * κ₃)
    (hM3_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, l1Dist (M3 t) (M2 t) ≤ C₁ * κ₃ * T * Real.exp T) :
    let c₁ : ℝ := 4 / (δ ^ 2 * δ₀_A)
    (∀ s : ℝ, ∀ p ∈ posSupport A,
      c₁⁻¹ ≤ probMass (semiDirectProb (fstProb (η3 s)) (G (M3 s)) (hG _)) p) ∧
    (∀ s : ℝ, ∀ p ∈ posSupport A,
      c₁⁻¹ ≤ probMass (semiDirectProb (fstProb (η2 s)) (G (M2 s)) (hG _)) p) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) T,
      |(klDiv (η3 s : Measure (S × S))
          (semiDirectProb (fstProb (η3 s)) (G (M3 s)) (hG _) : Measure (S × S))).toReal -
        (klDiv (η3 s : Measure (S × S))
          (semiDirectProb (fstProb (η3 s))
            (G (M2 (piecewiseConstantStepGrid κ₃ s))) (hG _) : Measure (S × S))).toReal| ≤
        L_G * (ε / 4 + 2 * c₁ * κ₃)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) T,
      |(klDiv (η3 s : Measure (S × S))
          (semiDirectProb (fstProb (η3 s))
            (G (M2 (piecewiseConstantStepGrid κ₃ s))) (hG _) : Measure (S × S))).toReal -
        (klDiv (η2 s : Measure (S × S))
          (semiDirectProb (fstProb (η2 s)) (G (M2 s)) (hG _) : Measure (S × S))).toReal| ≤
        2 * κ₃ * (2 * L_G + C₁) * (2 * |Real.log c₁| + c₁)) := by
  classical
  intro c₁
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_ge4 : 4 ≤ c₁ := by
    dsimp only [c₁]; rw [le_div_iff₀ (by positivity)]
    have h1 : δ ^ 2 * δ₀_A ≤ 1 / 8 := by
      have := mul_le_mul hδ_le hδA_le (by positivity) (by norm_num)
      linarith [show δ * (δ * δ₀_A) = δ ^ 2 * δ₀_A by ring]
    linarith
  have hc₁_lt1 : c₁⁻¹ < 1 := by
    have := div_lt_one hc₁_pos |>.mpr (by linarith : (1 : ℝ) < c₁)
    rwa [inv_eq_one_div]
  have hρ3_ref_low : ∀ s : ℝ, ∀ p ∈ posSupport A,
      c₁⁻¹ ≤ probMass (semiDirectProb (fstProb (η3 s)) (G (M3 s)) (hG _)) p := fun s p hp ↦ by
    rw [probMass_semiDirectProb]
    have hfst : δ ≤ probMass (fstProb (η3 s)) p.1 := by
      rw [probMass_fstProb]
      exact (hη3_low s p hp).trans
        (Finset.single_le_sum (fun z _ ↦ probMass_nonneg (η3 s) (p.1, z)) (Finset.mem_univ p.2))
    have hmin : δ / 4 ≤ minProbMass (M3 s) := le_minProbMass_iff.mpr (hM3_low s)
    have hGm : δ₀_A * (δ / 4) ≤ G (M3 s) p.1 p.2 :=
      (mul_le_mul_of_nonneg_left hmin hδ₀A_pos.le).trans (hG_low p.1 p.2 hp (M3 s))
    have hinv_le : c₁⁻¹ ≤ δ * (δ₀_A * (δ / 4)) := by
      dsimp only [c₁]; rw [inv_div]; linarith [show δ * (δ₀_A * (δ / 4)) = δ ^ 2 * δ₀_A / 4 by ring]
    exact hinv_le.trans (mul_le_mul hfst hGm (by positivity) (probMass_nonneg _ _))
  have hρ2_grid_low : ∀ s : ℝ, ∀ p ∈ posSupport A,
      c₁⁻¹ ≤ probMass (semiDirectProb (fstProb (η3 s))
        (G (M2 (piecewiseConstantStepGrid κ₃ s))) (hG _)) p := fun s p hp ↦ by
    rw [probMass_semiDirectProb]
    have hfst : δ ≤ probMass (fstProb (η3 s)) p.1 := by
      rw [probMass_fstProb]
      exact (hη3_low s p hp).trans
        (Finset.single_le_sum (fun z _ ↦ probMass_nonneg (η3 s) (p.1, z)) (Finset.mem_univ p.2))
    have hmin : δ / 2 ≤ minProbMass (M2 (piecewiseConstantStepGrid κ₃ s)) :=
      le_minProbMass_iff.mpr (hM2_low _)
    have hGm : δ₀_A * (δ / 4) ≤ G (M2 (piecewiseConstantStepGrid κ₃ s)) p.1 p.2 :=
      ((mul_le_mul_of_nonneg_left (by linarith : δ / 4 ≤ minProbMass (M2 _)) hδ₀A_pos.le)).trans
        (hG_low p.1 p.2 hp _)
    have hinv_le : c₁⁻¹ ≤ δ * (δ₀_A * (δ / 4)) := by
      dsimp only [c₁]; rw [inv_div]; linarith [show δ * (δ₀_A * (δ / 4)) = δ ^ 2 * δ₀_A / 4 by ring]
    exact hinv_le.trans (mul_le_mul hfst hGm (by positivity) (probMass_nonneg _ _))
  have hρ2_low : ∀ s : ℝ, ∀ p ∈ posSupport A,
      c₁⁻¹ ≤ probMass (semiDirectProb (fstProb (η2 s)) (G (M2 s)) (hG _)) p := fun s p hp ↦ by
    rw [probMass_semiDirectProb]
    have hfst : δ ≤ probMass (fstProb (η2 s)) p.1 := by
      rw [probMass_fstProb]
      exact (hη2_low s p hp).trans
        (Finset.single_le_sum (fun z _ ↦ probMass_nonneg (η2 s) (p.1, z)) (Finset.mem_univ p.2))
    have hmin : δ / 2 ≤ minProbMass (M2 s) := le_minProbMass_iff.mpr (hM2_low s)
    have hGm : δ₀_A * (δ / 4) ≤ G (M2 s) p.1 p.2 :=
      ((mul_le_mul_of_nonneg_left (by linarith : δ / 4 ≤ minProbMass (M2 s)) hδ₀A_pos.le)).trans
        (hG_low p.1 p.2 hp (M2 s))
    have hinv_le : c₁⁻¹ ≤ δ * (δ₀_A * (δ / 4)) := by
      dsimp only [c₁]; rw [inv_div]; linarith [show δ * (δ₀_A * (δ / 4)) = δ ^ 2 * δ₀_A / 4 by ring]
    exact hinv_le.trans (mul_le_mul hfst hGm (by positivity) (probMass_nonneg _ _))
  have hr3_diff : ∀ s ∈ Set.Icc (0 : ℝ) T,
      |(klDiv (η3 s : Measure (S × S))
          (semiDirectProb (fstProb (η3 s)) (G (M3 s)) (hG _) : Measure (S × S))).toReal -
        (klDiv (η3 s : Measure (S × S))
          (semiDirectProb (fstProb (η3 s))
            (G (M2 (piecewiseConstantStepGrid κ₃ s))) (hG _) : Measure (S × S))).toReal| ≤
        L_G * (ε / 4 + 2 * c₁ * κ₃) := fun s hs ↦ by
    have hac := abs_toReal_klDiv_sub_le_of_lower (E := posSupport A) (r := c₁⁻¹)
      (inv_pos.mpr hc₁_pos) (hη3_supp s) (hρ3_ref_low s) (hρ2_grid_low s)
    have hsum : ∑ p : S × S, (if p ∈ posSupport A then
        |probMass (semiDirectProb (fstProb (η3 s)) (G (M3 s)) (hG _)) p -
          probMass (semiDirectProb (fstProb (η3 s))
            (G (M2 (piecewiseConstantStepGrid κ₃ s))) (hG _)) p| else 0) ≤
        L_G * (ε / (4 * c₁) + 2 * κ₃) := by
      calc ∑ p : S × S, (if p ∈ posSupport A then
            |probMass (semiDirectProb (fstProb (η3 s)) (G (M3 s)) (hG _)) p -
              probMass (semiDirectProb (fstProb (η3 s))
                (G (M2 (piecewiseConstantStepGrid κ₃ s))) (hG _)) p| else 0)
          ≤ ∑ p : S × S, |probMass (semiDirectProb (fstProb (η3 s)) (G (M3 s)) (hG _)) p -
              probMass (semiDirectProb (fstProb (η3 s))
                (G (M2 (piecewiseConstantStepGrid κ₃ s))) (hG _)) p| :=
              Finset.sum_le_sum fun p _ ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]
        _ = ∑ x : S, ∑ y : S, probMass (fstProb (η3 s)) x *
              |G (M3 s) x y - G (M2 (piecewiseConstantStepGrid κ₃ s)) x y| := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            rw [probMass_semiDirectProb, probMass_semiDirectProb, ← mul_sub, abs_mul,
              abs_of_nonneg (probMass_nonneg _ x)]
        _ ≤ ∑ x : S, ∑ y : S, |G (M3 s) x y - G (M2 (piecewiseConstantStepGrid κ₃ s)) x y| :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
              mul_le_of_le_one_left (abs_nonneg _) (probMass_le_one _ x)
        _ ≤ L_G * l1Dist (M3 s) (M2 (piecewiseConstantStepGrid κ₃ s)) := hLipG.2 _ _
        _ ≤ L_G * (l1Dist (M3 s) (M2 s) + l1Dist (M2 s) (M2 (piecewiseConstantStepGrid κ₃ s))) :=
            mul_le_mul_of_nonneg_left (l1Dist_triangle _ _ _) hLG_pos.le
        _ ≤ L_G * (ε / (4 * c₁) + 2 * κ₃) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ((hM3_diff s hs).trans hκ₃_c₁) ?_)
              hLG_pos.le
            exact (hM2_lip s hs.1 _ (piecewiseConstantStepGrid_nonneg hκ₃_pos hs.1)).trans
              (mul_le_mul_of_nonneg_left (abs_sub_piecewiseConstantStepGrid_le hκ₃_pos) zero_le_two)
    rw [inv_inv] at hac
    calc _ ≤ c₁ * (L_G * (ε / (4 * c₁) + 2 * κ₃)) :=
          hac.trans (mul_le_mul_of_nonneg_left hsum hc₁_pos.le)
      _ = L_G * (ε / 4 + 2 * c₁ * κ₃) := by field_simp [hc₁_pos.ne']
  have hgrid_kl_diff : ∀ s ∈ Set.Icc (0 : ℝ) T,
      |(klDiv (η3 s : Measure (S × S))
          (semiDirectProb (fstProb (η3 s))
            (G (M2 (piecewiseConstantStepGrid κ₃ s))) (hG _) : Measure (S × S))).toReal -
        (klDiv (η2 s : Measure (S × S))
          (semiDirectProb (fstProb (η2 s)) (G (M2 s)) (hG _) : Measure (S × S))).toReal| ≤
        2 * κ₃ * (2 * L_G + C₁) * (2 * |Real.log c₁| + c₁) := fun s hs ↦ by
    have hc₁_le_δ : c₁⁻¹ ≤ δ := by
      dsimp only [c₁]; rw [inv_div]
      nlinarith [mul_pos hδ_pos hδ₀A_pos, hδA_le]
    have hlow1 : ∀ p ∈ posSupport A, c₁⁻¹ ≤ probMass (η3 s) p :=
      fun p hp ↦ hc₁_le_δ.trans (hη3_low s p hp)
    have hlow2 : ∀ p ∈ posSupport A, c₁⁻¹ ≤ probMass (η2 s) p :=
      fun p hp ↦ hc₁_le_δ.trans (hη2_low s p hp)
    have hjoint := abs_toReal_klDiv_sub_le_joint (E := posSupport A) (γ := c₁⁻¹)
      (inv_pos.mpr hc₁_pos) hc₁_lt1.le (hη3_supp s) (hη2_supp s) hlow1 hlow2
      (hρ2_grid_low s) (hρ2_low s)
    rw [Real.log_inv, abs_neg, inv_inv] at hjoint
    have hl1_η : l1Dist (η3 s) (η2 s) ≤ C₁ * κ₃ := hη3_dist s hs
    have hl1_ρ : l1Dist
        (semiDirectProb (fstProb (η3 s)) (G (M2 (piecewiseConstantStepGrid κ₃ s))) (hG _))
        (semiDirectProb (fstProb (η2 s)) (G (M2 s)) (hG _)) ≤
        C₁ * κ₃ + 2 * L_G * κ₃ := by
      have hfst_bd : l1Dist (fstProb (η3 s)) (fstProb (η2 s)) ≤ C₁ * κ₃ :=
        (l1Dist_fstProb_le _ _).trans hl1_η
      have hG_bd : ∑ x : S, ∑ y : S,
          |G (M2 (piecewiseConstantStepGrid κ₃ s)) x y - G (M2 s) x y| ≤ 2 * L_G * κ₃ := by
        have hm2 : l1Dist (M2 (piecewiseConstantStepGrid κ₃ s)) (M2 s) ≤ 2 * κ₃ := by
          refine (hM2_lip (piecewiseConstantStepGrid κ₃ s)
            (piecewiseConstantStepGrid_nonneg hκ₃_pos hs.1) s hs.1).trans ?_
          rw [abs_sub_comm (piecewiseConstantStepGrid κ₃ s) s]
          exact mul_le_mul_of_nonneg_left (abs_sub_piecewiseConstantStepGrid_le hκ₃_pos) zero_le_two
        exact ((hLipG.2 _ _).trans (mul_le_mul_of_nonneg_left hm2 hLG_pos.le)).trans_eq (by ring)
      calc l1Dist (semiDirectProb (fstProb (η3 s))
              (G (M2 (piecewiseConstantStepGrid κ₃ s))) (hG _))
            (semiDirectProb (fstProb (η2 s)) (G (M2 s)) (hG _))
          = ∑ p : S × S, |probMass (semiDirectProb (fstProb (η3 s))
              (G (M2 (piecewiseConstantStepGrid κ₃ s))) (hG _)) p -
              probMass (semiDirectProb (fstProb (η2 s)) (G (M2 s)) (hG _)) p| :=
            l1Dist_eq_sum _ _
        _ ≤ l1Dist (fstProb (η3 s)) (fstProb (η2 s)) + ∑ x : S, ∑ y : S,
              |G (M2 (piecewiseConstantStepGrid κ₃ s)) x y - G (M2 s) x y| :=
            sum_abs_probMass_semiDirectProb_sub_le _ _ _ _
        _ ≤ C₁ * κ₃ + 2 * L_G * κ₃ := add_le_add hfst_bd hG_bd
    have hsum_l1 : l1Dist (η3 s) (η2 s) + l1Dist
        (semiDirectProb (fstProb (η3 s)) (G (M2 (piecewiseConstantStepGrid κ₃ s))) (hG _))
        (semiDirectProb (fstProb (η2 s)) (G (M2 s)) (hG _)) ≤ 2 * κ₃ * (L_G + C₁) := by
      have h1 := add_le_add hl1_η hl1_ρ
      linarith
    have hstep_le : (2 * |Real.log c₁| + c₁) * (2 * κ₃ * (L_G + C₁)) ≤
        2 * κ₃ * (2 * L_G + C₁) * (2 * |Real.log c₁| + c₁) := by
      have h1 : 2 * κ₃ * (L_G + C₁) ≤ 2 * κ₃ * (2 * L_G + C₁) := by
        nlinarith [hκ₃_pos, hLG_pos]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    exact (hjoint.trans (mul_le_mul_of_nonneg_left hsum_l1 (by positivity))).trans hstep_le
  exact ⟨hρ3_ref_low, hρ2_low, hr3_diff, hgrid_kl_diff⟩

omit [Nonempty S] in
private theorem klDiv_piecewise_cost_le {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ} {L_G : ℝ}
    (hLipG : HasKernelLipschitz G L_G) (hLG_pos : 0 < L_G) (hLG_le : L_G ≤ (Fintype.card S : ℝ))
    {F : ProbabilityMeasure S → ℝ} {L_F : ℝ} (hLF : 0 < L_F)
    (hFLip : ∀ m₁ m₂, |F m₁ - F m₂| ≤ L_F * l1Dist m₁ m₂)
    {T κ₃ C₁ δ δ₀_A ε : ℝ} (hT_pos : 0 < T) (hκ₃_pos : 0 < κ₃) (hC₁_pos : 0 < C₁) (hε : 0 < ε)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hδ₀A_pos : 0 < δ₀_A) (hδA_le : δ * δ₀_A ≤ 1 / 2)
    (hκ₃_F : C₁ * κ₃ * T * Real.exp T ≤ (ε / 2) * min 1 L_F⁻¹)
    (hκ₃_Dexp : κ₃ * (2 * (2 * L_G + C₁) * (2 * |Real.log (4 / (δ ^ 2 * δ₀_A))| +
      4 / (δ ^ 2 * δ₀_A)) + 2 * (4 / (δ ^ 2 * δ₀_A)) * L_G) ≤ ε)
    {η2 η3 : ℝ → ProbabilityMeasure (S × S)} {M2 M3 : ℝ → ProbabilityMeasure S}
    (hη2_m : Measurable η2) (hM2_c : Continuous M2)
    (hη3_m : Measurable η3) (hM3_c : Continuous M3)
    (hη2_supp : ∀ s : ℝ, ∀ p ∉ posSupport A, probMass (η2 s) p = 0)
    (hη3_supp : ∀ s : ℝ, ∀ p ∉ posSupport A, probMass (η3 s) p = 0)
    (hM3_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, l1Dist (M3 t) (M2 t) ≤ C₁ * κ₃ * T * Real.exp T)
    (hρ3_ref_low : ∀ s : ℝ, ∀ p ∈ posSupport A,
      (4 / (δ ^ 2 * δ₀_A))⁻¹ ≤ probMass (semiDirectProb (fstProb (η3 s)) (G (M3 s)) (hG _)) p)
    (hρ2_low : ∀ s : ℝ, ∀ p ∈ posSupport A,
      (4 / (δ ^ 2 * δ₀_A))⁻¹ ≤ probMass (semiDirectProb (fstProb (η2 s)) (G (M2 s)) (hG _)) p)
    (hr3_diff : ∀ s ∈ Set.Icc (0 : ℝ) T,
      |(klDiv (η3 s : Measure (S × S))
          (semiDirectProb (fstProb (η3 s)) (G (M3 s)) (hG _) : Measure (S × S))).toReal -
        (klDiv (η3 s : Measure (S × S))
          (semiDirectProb (fstProb (η3 s))
            (G (M2 (piecewiseConstantStepGrid κ₃ s))) (hG _) : Measure (S × S))).toReal| ≤
        L_G * (ε / 4 + 2 * (4 / (δ ^ 2 * δ₀_A)) * κ₃))
    (hgrid_kl_diff : ∀ s ∈ Set.Icc (0 : ℝ) T,
      |(klDiv (η3 s : Measure (S × S))
          (semiDirectProb (fstProb (η3 s))
            (G (M2 (piecewiseConstantStepGrid κ₃ s))) (hG _) : Measure (S × S))).toReal -
        (klDiv (η2 s : Measure (S × S))
          (semiDirectProb (fstProb (η2 s)) (G (M2 s)) (hG _) : Measure (S × S))).toReal| ≤
        2 * κ₃ * (2 * L_G + C₁) *
          (2 * |Real.log (4 / (δ ^ 2 * δ₀_A))| + 4 / (δ ^ 2 * δ₀_A)))
    (hcost2_le : F (M2 T) + Real.exp (-T) * ∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
      (klDiv (η2 s : Measure (S × S))
        (semiDirectProb (fstProb (η2 s)) (G (M2 s)) (hG _) : Measure (S × S))).toReal ≤
      (laplaceDual (simcRate G hG A) F).toReal + (4 + (Fintype.card S : ℝ)) * ε) :
    F (M3 T) + Real.exp (-T) * ∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
      (klDiv (η3 s : Measure (S × S))
        (semiDirectProb (fstProb (η3 s)) (G (M3 s)) (hG _) : Measure (S × S))).toReal ≤
      (laplaceDual (simcRate G hG A) F).toReal + (6 + 2 * (Fintype.card S : ℝ)) * ε := by
  let c₁ : ℝ := 4 / (δ ^ 2 * δ₀_A)
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_ge4 : 4 ≤ c₁ := by
    dsimp only [c₁]; rw [le_div_iff₀ (by positivity)]
    have h1 : δ ^ 2 * δ₀_A ≤ 1 / 8 := by
      have := mul_le_mul hδ_le hδA_le (by positivity) (by norm_num)
      linarith [show δ * (δ * δ₀_A) = δ ^ 2 * δ₀_A by ring]
    linarith
  have hc₁_lt1 : c₁⁻¹ < 1 := by
    have := div_lt_one hc₁_pos |>.mpr (by linarith : (1 : ℝ) < c₁)
    rwa [inv_eq_one_div]
  let ρ3_fn : ℝ → ProbabilityMeasure (S × S) := fun s ↦
    semiDirectProb (fstProb (η3 s)) (G (M3 s)) (hG _)
  let ρ2_fn : ℝ → ProbabilityMeasure (S × S) := fun s ↦
    semiDirectProb (fstProb (η2 s)) (G (M2 s)) (hG _)
  have hρ3_m : Measurable ρ3_fn := measurable_iff_forall_probMass.mpr fun p ↦ by
    have h_eq : (fun x ↦ probMass (ρ3_fn x) p) =
        fun x ↦ probMass (fstProb (η3 x)) p.1 * G (M3 x) p.1 p.2 := funext fun x ↦ by
      dsimp only [ρ3_fn]; rw [probMass_semiDirectProb]
    rw [h_eq]
    exact ((measurable_iff_forall_probMass.mp (measurable_fstProb.comp hη3_m)) p.1).mul
      (((hLipG.continuous_apply p.1 p.2).comp hM3_c).measurable)
  have hρ2_m : Measurable ρ2_fn := measurable_iff_forall_probMass.mpr fun p ↦ by
    have h_eq : (fun x ↦ probMass (ρ2_fn x) p) =
        fun x ↦ probMass (fstProb (η2 x)) p.1 * G (M2 x) p.1 p.2 := funext fun x ↦ by
      dsimp only [ρ2_fn]; rw [probMass_semiDirectProb]
    rw [h_eq]
    exact ((measurable_iff_forall_probMass.mp (measurable_fstProb.comp hη2_m)) p.1).mul
      (((hLipG.continuous_apply p.1 p.2).comp hM2_c).measurable)
  have hkl3_i : IntegrableOn (fun s ↦ Real.exp s *
      (klDiv (η3 s : Measure (S × S)) (ρ3_fn s : Measure (S × S))).toReal) (Set.Icc 0 T) :=
    integrableOn_Icc_of_measurable_bounded
      (Real.continuous_exp.measurable.mul
        (ENNReal.measurable_toReal.comp (measurable_klDiv_probMeasure.comp (hη3_m.prodMk hρ3_m))))
      (C := Real.exp T * |Real.log c₁⁻¹|) fun s hs ↦ by
        have hle := klDiv_le_ofReal_abs_log_of_lower (inv_pos.mpr hc₁_pos) hc₁_lt1.le
          (hη3_supp s) (hρ3_ref_low s)
        change |Real.exp s * (klDiv (η3 s : Measure (S × S))
          (ρ3_fn s : Measure (S × S))).toReal| ≤ _
        rw [abs_mul, abs_of_pos (Real.exp_pos s), abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul (Real.exp_le_exp.mpr hs.2)
          (by simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle)
          ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hkl2_i : IntegrableOn (fun s ↦ Real.exp s *
      (klDiv (η2 s : Measure (S × S)) (ρ2_fn s : Measure (S × S))).toReal) (Set.Icc 0 T) :=
    integrableOn_Icc_of_measurable_bounded
      (Real.continuous_exp.measurable.mul
        (ENNReal.measurable_toReal.comp (measurable_klDiv_probMeasure.comp (hη2_m.prodMk hρ2_m))))
      (C := Real.exp T * |Real.log c₁⁻¹|) fun s hs ↦ by
        have hle := klDiv_le_ofReal_abs_log_of_lower (inv_pos.mpr hc₁_pos) hc₁_lt1.le
          (hη2_supp s) (hρ2_low s)
        change |Real.exp s * (klDiv (η2 s : Measure (S × S))
          (ρ2_fn s : Measure (S × S))).toReal| ≤ _
        rw [abs_mul, abs_of_pos (Real.exp_pos s), abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul (Real.exp_le_exp.mpr hs.2)
          (by simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle)
          ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hF_diff : |F (M3 T) - F (M2 T)| ≤ ε / 2 := by
    have h1 := (hFLip (M3 T) (M2 T)).trans (mul_le_mul_of_nonneg_left
      (hM3_diff T ⟨hT_pos.le, le_rfl⟩) hLF.le)
    have h2 : C₁ * κ₃ * T * Real.exp T ≤ (ε / 2) * L_F⁻¹ :=
      hκ₃_F.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    calc |F (M3 T) - F (M2 T)| ≤ L_F * (C₁ * κ₃ * T * Real.exp T) := h1
      _ ≤ L_F * ((ε / 2) * L_F⁻¹) := mul_le_mul_of_nonneg_left h2 hLF.le
      _ = ε / 2 := by field_simp [hLF.ne']
  let errC : ℝ := L_G * (ε / 4 + 2 * c₁ * κ₃) +
    2 * κ₃ * (2 * L_G + C₁) * (2 * |Real.log c₁| + c₁)
  have herr_nn : 0 ≤ errC := by positivity
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Real.exp s * (klDiv (η3 s : Measure (S × S)) (ρ3_fn s : Measure (S × S))).toReal ≤
        Real.exp s * (klDiv (η2 s : Measure (S × S)) (ρ2_fn s : Measure (S × S))).toReal +
          Real.exp s * errC := fun s hs ↦ by
    have h1 := (abs_le.mp (hr3_diff s hs)).2; have h2 := (abs_le.mp (hgrid_kl_diff s hs)).2
    have h3 : (klDiv (η3 s : Measure (S × S)) (ρ3_fn s : Measure (S × S))).toReal ≤
        (klDiv (η2 s : Measure (S × S)) (ρ2_fn s : Measure (S × S))).toReal + errC := by
      dsimp only [ρ3_fn, ρ2_fn, errC]; linarith
    exact (mul_le_mul_of_nonneg_left h3 (Real.exp_pos s).le).trans_eq (mul_add _ _ _)
  have hadd_i := hkl2_i.add
    ((Real.continuous_exp.continuousOn.mul (continuousOn_const (c := errC))).integrableOn_Icc
      (μ := volume))
  have hint_le : ∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
      (klDiv (η3 s : Measure (S × S)) (ρ3_fn s : Measure (S × S))).toReal ≤
      (∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
        (klDiv (η2 s : Measure (S × S)) (ρ2_fn s : Measure (S × S))).toReal) +
        Real.exp T * errC := by
    have hterm2 : ∫ s in Set.Icc (0 : ℝ) T, Real.exp s * errC ≤ Real.exp T * errC := by
      rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hT_pos.le, integral_exp, Real.exp_zero]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos T]) herr_nn
    calc ∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
          (klDiv (η3 s : Measure (S × S)) (ρ3_fn s : Measure (S × S))).toReal
        ≤ ∫ s in Set.Icc (0 : ℝ) T, (Real.exp s *
            (klDiv (η2 s : Measure (S × S)) (ρ2_fn s : Measure (S × S))).toReal +
            Real.exp s * errC) := setIntegral_mono_on hkl3_i hadd_i measurableSet_Icc hpt
      _ = (∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
            (klDiv (η2 s : Measure (S × S)) (ρ2_fn s : Measure (S × S))).toReal) +
            ∫ s in Set.Icc (0 : ℝ) T, Real.exp s * errC :=
          integral_add hkl2_i ((Real.continuous_exp.continuousOn.mul
            continuousOn_const).integrableOn_Icc (μ := volume))
      _ ≤ _ := add_le_add_right hterm2 _
  have hexp_mul_eq : Real.exp (-T) * Real.exp T = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul_int := mul_le_mul_of_nonneg_left hint_le (Real.exp_pos (-T)).le
  rw [mul_add, ← mul_assoc (Real.exp (-T)) (Real.exp T), hexp_mul_eq, one_mul] at hmul_int
  have herr_bd : errC ≤ L_G * (ε / 4) + ε := by
    have hD : 2 * c₁ * L_G * κ₃ + 2 * κ₃ * (2 * L_G + C₁) * (2 * |Real.log c₁| + c₁) =
        κ₃ * (2 * (2 * L_G + C₁) * (2 * |Real.log c₁| + c₁) + 2 * c₁ * L_G) := by ring
    dsimp only [errC]; linarith [hκ₃_Dexp, hD]
  have hF3_bd : F (M3 T) ≤ F (M2 T) + ε / 2 := by linarith [(abs_le.mp hF_diff).2]
  have hLG2 : (L_G * (ε / 4) + ε) + ε / 2 + (4 + (Fintype.card S : ℝ)) * ε ≤
      (6 + 2 * (Fintype.card S : ℝ)) * ε := by
    nlinarith [mul_le_mul hLG_le (by linarith : ε / 4 ≤ ε) (by positivity) (Nat.cast_nonneg _), hε]
  change F (M3 T) + Real.exp (-T) * ∫ s in Set.Icc (0 : ℝ) T, Real.exp s *
    (klDiv (η3 s : Measure (S × S)) (ρ3_fn s : Measure (S × S))).toReal ≤ _
  linarith [hmul_int, herr_bd, hF3_bd, hcost2_le, hLG2]

/-- Step 3 of Section 5 (`\label{sec:piecewiseconstant}`, `\eqref{eq:1208}`–`\eqref{eq:219}`,
`main.tex:1478-1596`): piecewise-constant discretization of $(\hat\eta^2, \hat M^2)$ yields a
`PiecewiseConstantNearOptimalControl`. -/
theorem exists_piecewiseConstant_nearOptimal_control
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m))
    {A : Matrix S S ℝ} (hAff : IsKernelAffine G) (hComm : HasCommunicationStructure G A)
    (hFix : HasPositiveFixedPoint G) {F : ProbabilityMeasure S → ℝ} {L_F : ℝ} (hLF : 0 < L_F)
    (hFLip : ∀ m₁ m₂, |F m₁ - F m₂| ≤ L_F * l1Dist m₁ m₂) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (PiecewiseConstantNearOptimalControl G hG A F ε) := by
  classical
  rcases exists_lipschitz_nearOptimal_control hG hAff hComm hFix hLF hFLip hε with
    ⟨δ₀_A, T, δ, δ₀_M1, C₁, q, Q, η2, M2,
      hδ₀A_pos, hG_low, hT_ge1, hδ_pos, hδ_le, hδA_le, hδM_pos, hδM_le, hC₁_pos,
      hT_bnd1, hT_bnd2, hη2_m, hM2_c, hη2_bal, hη2_low, hη2_supp, hη2_lip, hM2_low,
      hM2_zero, hM2_eq, hM2_lip, hcost2_le, hQ_stoch, hQ_irr, hQ_zero, hQ_low, hQ_stat, hQ_uniq⟩
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos hT_ge1
  let L_G : ℝ := (Fintype.card S : ℝ)
  have hLipG : HasKernelLipschitz G L_G := hAff.hasKernelLipschitz_card hG
  have hLG_pos : 0 < L_G := Nat.cast_pos.mpr Fintype.card_pos
  let c₁ : ℝ := 4 / (δ ^ 2 * δ₀_A); have hc₁_pos : 0 < c₁ := by positivity
  let bound₂ : ℝ := min ((ε / 2) * min 1 L_F⁻¹) (min (ε / (4 * c₁)) (δ / 4))
  let D_exp : ℝ := 2 * (2 * L_G + C₁) * (2 * |Real.log c₁| + c₁) + 2 * c₁ * L_G
  let κ₃ : ℝ := min (min (T / 2) ((bound₂ / (C₁ * T * Real.exp T)) / 2))
    (ε / (D_exp + 1))
  have hD_exp_pos : 0 < D_exp := by positivity
  have hbound₂_pos : 0 < bound₂ :=
    lt_min (mul_pos (half_pos hε) (lt_min zero_lt_one (inv_pos.mpr hLF)))
      (lt_min (div_pos hε (by positivity)) (by positivity))
  have hκ₃_pos : 0 < κ₃ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hκ₃_diff : C₁ * κ₃ * T * Real.exp T ≤ bound₂ := by
    have h1 : κ₃ ≤ (bound₂ / (C₁ * T * Real.exp T)) / 2 :=
      (min_le_left _ _).trans (min_le_right _ _)
    have h2 : 0 < C₁ * T * Real.exp T := by positivity
    calc C₁ * κ₃ * T * Real.exp T = κ₃ * (C₁ * T * Real.exp T) := by ring
      _ ≤ ((bound₂ / (C₁ * T * Real.exp T)) / 2) * (C₁ * T * Real.exp T) :=
          mul_le_mul_of_nonneg_right h1 h2.le
      _ = bound₂ / 2 := by field_simp [h2.ne']
      _ ≤ bound₂ := half_le_self hbound₂_pos.le
  have hκ₃_F : C₁ * κ₃ * T * Real.exp T ≤ (ε / 2) * min 1 L_F⁻¹ := hκ₃_diff.trans (min_le_left _ _)
  have hκ₃_c₁ : C₁ * κ₃ * T * Real.exp T ≤ ε / (4 * c₁) :=
    hκ₃_diff.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ₃_δ : C₁ * κ₃ * T * Real.exp T ≤ δ / 4 :=
    hκ₃_diff.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκ₃_Dexp : κ₃ * D_exp ≤ ε := by
    have h2 : κ₃ * (D_exp + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [mul_pos hκ₃_pos zero_lt_one]
  let l₀ : ℕ := Nat.floor (T * κ₃⁻¹)
  let η3 := step3Eta T κ₃ η2
  have ⟨hη3_m, hη3_const_block, hη3_const_tail, hη3_dist⟩ :=
    step3Eta_properties hT_pos hκ₃_pos hC₁_pos hη2_lip
  let M3 : ℝ → ProbabilityMeasure S := timeRevODESolution q η3 hη3_m
  have hM3_c : Continuous M3 := continuous_timeRevODESolution q η3 hη3_m
  have hM3_zero : M3 0 = q := timeRevODESolution_zero q η3 hη3_m
  have hM3_eq : ∀ t : ℝ, 0 ≤ t → ∀ x : S, probMass (M3 t) x = probMass q x +
      (∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η3 s)) x) -
      ∫ s in Set.Icc (0 : ℝ) t, probMass (M3 s) x := fun t ht x ↦
    timeRevODESolution_integral_eq q η3 hη3_m ht x
  have hM3_lip : ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → l1Dist (M3 s) (M3 t) ≤ 2 * |s - t| :=
    fun s hs t ht ↦ l1Dist_timeRevODESolution_le_two_mul q η3 hη3_m ht hs
  have hη3_bal : ∀ s : ℝ, fstProb (η3 s) = sndProb (η3 s) :=
    fun s ↦ by dsimp only [η3, step3Eta]; split_ifs <;> exact hη2_bal _
  have hη3_low : ∀ s : ℝ, ∀ p ∈ posSupport A, δ ≤ probMass (η3 s) p :=
    fun s p hp ↦ by dsimp only [η3, step3Eta]; split_ifs <;> exact hη2_low _ p hp
  have hη3_supp : ∀ s : ℝ, ∀ p ∉ posSupport A, probMass (η3 s) p = 0 :=
    fun s p hp ↦ by dsimp only [η3, step3Eta]; split_ifs <;> exact hη2_supp _ p hp
  have ⟨hM3_diff, hM3_low_fn⟩ := step3_ode_diff_low hG hComm hT_pos hκ₃_pos hC₁_pos hδ_pos
    hη2_m hM2_c hη3_m hM2_low hM2_zero hM2_eq hη3_low hη3_dist
  have hM3_low : ∀ s : ℝ, ∀ x : S, δ / 4 ≤ probMass (M3 s) x := hM3_low_fn hκ₃_δ
  have ⟨hρ3_ref_low, hρ2_low, hr3_diff, hgrid_kl_diff⟩ :=
    klDiv_piecewise_diff_le hG hLipG hLG_pos hκ₃_pos hδ_pos hδ_le hδ₀A_pos hδA_le hG_low
      hκ₃_c₁ hη2_low hη2_supp hη3_low hη3_supp hM2_low hM2_lip hM3_low hη3_dist hM3_diff
  have hcost3 := klDiv_piecewise_cost_le hG hLipG hLG_pos le_rfl hLF hFLip hT_pos hκ₃_pos hC₁_pos hε
    hδ_pos hδ_le hδ₀A_pos hδA_le hκ₃_F hκ₃_Dexp hη2_m hM2_c hη3_m hM3_c hη2_supp hη3_supp
    hM3_diff hρ3_ref_low hρ2_low hr3_diff hgrid_kl_diff hcost2_le
  exact ⟨⟨δ₀_A, T, κ₃, l₀, δ, δ₀_M1, q, Q, η3, M3, hδ₀A_pos, hG_low, hT_ge1, hκ₃_pos, rfl, hδ_pos,
    hδ_le, hδA_le, hδM_pos, hδM_le, hT_bnd1, hT_bnd2, hη3_m, hM3_c, hη3_bal, hη3_low, hη3_supp,
    hη3_const_block, hη3_const_tail, hM3_low, hM3_zero, hM3_eq, hM3_lip, hcost3, hQ_stoch, hQ_irr,
    hQ_zero, hQ_low, hQ_stat, hQ_uniq⟩⟩

theorem exists_piecewiseConstant_nearOptimal_control_counterexampleKernel
    {F : ProbabilityMeasure (Fin 2) → ℝ} {L_F : ℝ} (hLF : 0 < L_F)
    (hFLip : ∀ m₁ m₂, |F m₁ - F m₂| ≤ L_F * l1Dist m₁ m₂) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (PiecewiseConstantNearOptimalControl counterexampleKernel
      isStochasticMatrix_counterexampleKernel (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) F ε) :=
  exists_piecewiseConstant_nearOptimal_control isStochasticMatrix_counterexampleKernel
    not_hasKernelLipschitz_one_counterexampleKernel.1.2.2.1
    not_hasKernelLipschitz_one_counterexampleKernel.1.2.2.2.1
    not_hasKernelLipschitz_one_counterexampleKernel.1.2.2.2.2.1 hLF hFLip hε

end PiecewiseConstantDiscretization

end Papers.arxiv_2304_01384
