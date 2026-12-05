module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luke S. Baker, Sachin Shivakumar, Dieter Armbruster, Rodrigo B. Platte, and Anatoly Zlotnik,
"Linear System Analysis and Optimal Control of Natural Gas Dynamics in Pipeline Networks",
arXiv:2305.06658 (v6), https://arxiv.org/abs/2305.06658. Original paper copyright
(c) 2023-2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_06658/README.md. -/

public import Papers.arxiv_2305_06658.ODEExistence

import PaperLib.Probability.MarkovProcess.MatrixUniformization
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Counterexample to the Literal `exp (τ • A)` Kernel in Theorem 3

This module provides an explicit counterexample on `unitSubsonicPipeNetwork` showing that the
literal printed matrix-exponential kernel $e^{\overline{A}\tau}$ (in place of the Duhamel
kernel $e^{\overline{A}(t - \tau)}$) in `\eqref{eq:tight_error_bound}` (`autosam.tex:569`) and
Theorem 3's `\eqref{eq:tv_bound}` (`autosam.tex:606, 617`) fails strictly for every positive
constant $c > 0$, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `GasNetwork.exists_counterexample_literal_timeVarying_error_bound`: for every `c > 0`, constructs
  `T > 0`, `t ∈ [0, T]`, a continuous withdrawal profile `w`, a variation envelope `0 ≤ γ(τ) ≤ 1/4`
  with `IntervalIntegrable (fun τ ↦ γ τ ^ 2) volume 0 t`, and exact nonlinear and linearized IVP
  solutions starting at the subsonic nominal equilibrium `(unitSubsonicNomDensity,
  unitSubsonicNomFlux)` that satisfy the `γ`-relative box on `[0, T]` while strictly violating both
  literal `exp (τ • A)` bounds at `t`.

## Source correspondence

* Section 7 (`sec:error`), `\eqref{eq:tight_error_bound}` (`autosam.tex:569`), Theorem 3
  `\eqref{eq:tv_bound}` (`autosam.tex:606, 617`):
  `GasNetwork.exists_counterexample_literal_timeVarying_error_bound`.
-/

public section

namespace Papers.arxiv_2305_06658

open Filter MeasureTheory Metric Set
open scoped Matrix NNReal Topology

namespace GasNetwork

section LiteralConvolutionCounterexample

private lemma continuousOn_sum_univ {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] [Fintype ι] {f : ι → α → β} {t : Set α}
    (hf : ∀ i : ι, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i : ι, f i x) t := by
  classical
  have hgen : ∀ s : Finset ι, ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hfun]; exact (hf a).add ih
  exact hgen Finset.univ

private lemma exists_stateError_pos_unitSubsonicPipe_step
    {h : ℝ} (hh : 0 < h) {ρ₀ ρLin₀ : ℝ → Fin 1 → ℝ} {φ₀ φLin₀ : ℝ → Fin 1 → ℝ}
    (hnl : unitSubsonicPipeNetwork.IsInertialNonlinearODESolution ρ₀ φ₀
      (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply)
      (fun τ _ ↦ Real.pi / 8 + max 0 τ) (Set.Icc 0 h))
    (hl : unitSubsonicPipeNetwork.IsInertialLinearODESolution
      unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) unitSubsonicNomSupply
      ρLin₀ φLin₀ (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply)
      (fun τ _ ↦ Real.pi / 8 + max 0 τ) (Set.Icc 0 h))
    (hφ_box : ∀ u ∈ Set.Icc 0 h,
      |φ₀ u 0 - unitSubsonicNomFlux 0| ≤ (1 / 4 : ℝ) * unitSubsonicNomFlux 0) :
    ∃ u ∈ Set.Icc 0 h,
      0 < ‖stateError (ρ₀ u) (ρLin₀ u) (φ₀ u) (φLin₀ u)‖ := by
  by_contra hno
  push Not at hno
  have heq_on : ∀ u ∈ Set.Icc 0 h,
      Sum.elim (ρ₀ u) (φ₀ u) = Sum.elim (ρLin₀ u) (φLin₀ u) := fun u hu ↦ by
    have herr0 : stateError (ρ₀ u) (ρLin₀ u) (φ₀ u) (φLin₀ u) = 0 :=
      norm_le_zero_iff.mp (hno u hu)
    rwa [stateError_def, sub_eq_zero] at herr0
  have hφ_pos_of_mem : ∀ {u : ℝ}, u ∈ Set.Icc 0 h → 0 < φ₀ u 0 := fun {u} hu_icc ↦ by
    have hbox := (abs_sub_le_iff.mp (hφ_box u hu_icc)).2
    rw [unitSubsonicNomFlux_apply] at hbox
    linarith
  have hφ_eq : ∀ u ∈ Set.Ioo 0 h, φ₀ u 0 = ρ₀ u 0 / 2 := fun u hu ↦ by
    have hu_icc : u ∈ Set.Icc 0 h := Set.Ioo_subset_Icc_self hu
    have hev : (fun τ ↦ Sum.elim (ρ₀ τ) (φ₀ τ)) =ᶠ[𝓝 u]
        fun τ ↦ Sum.elim (ρLin₀ τ) (φLin₀ τ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun τ hτ ↦
        heq_on τ (Set.Ioo_subset_Icc_self hτ)
    have hrhs_eq : unitSubsonicPipeNetwork.nonlinearStateRhs (ρ₀ u) (φ₀ u)
        (fun _ ↦ 1) unitSubsonicNomSupply (fun _ ↦ Real.pi / 8 + max 0 u) =
        unitSubsonicPipeNetwork.linearStateRhs unitSubsonicNomDensity unitSubsonicNomFlux
          (fun _ ↦ 1) unitSubsonicNomSupply (ρLin₀ u) (φLin₀ u)
          (fun _ ↦ 1) unitSubsonicNomSupply (fun _ ↦ Real.pi / 8 + max 0 u) :=
      ((hnl u hu_icc).2.congr_of_eventuallyEq hev.symm).unique (hl u hu_icc)
    have hρu : ρ₀ u = ρLin₀ u := funext fun j ↦ congr_fun (heq_on u hu_icc) (Sum.inl j)
    have hφu : φ₀ u = φLin₀ u := funext fun k ↦ congr_fun (heq_on u hu_icc) (Sum.inr k)
    have hrem_eq := unitSubsonicPipeNetwork.nonlinearStateRhs_sub_linearStateRhs
      unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) unitSubsonicNomSupply
      (ρ₀ u) (ρLin₀ u) (φ₀ u) (φLin₀ u) (fun _ ↦ Real.pi / 8 + max 0 u)
    rw [hrhs_eq, sub_self, ← hρu, ← hφu, stateError_self, Matrix.mulVec_zero, zero_add] at hrem_eq
    have hρ_pos : 0 < ρ₀ u 0 := (hnl u hu_icc).1 0
    have hrem_inr := congr_fun hrem_eq.symm (Sum.inr 0)
    rw [unitSubsonicPipe_stateErrorRemainder_inr (ρ₀ u) (φ₀ u) hρ_pos
      (hφ_pos_of_mem hu_icc).le, Pi.zero_apply] at hrem_inr
    have hsq : (φ₀ u 0 - ρ₀ u 0 / 2) ^ 2 = 0 := by
      have hne : ρ₀ u 0 ≠ 0 := hρ_pos.ne'
      field_simp at hrem_inr; linarith
    linarith [sq_eq_zero_iff.mp hsq]
  have hρ_eq : ∀ u ∈ Set.Ioo 0 h, ρ₀ u 0 = 1 + (4 / (3 * Real.pi)) * u := fun u hu ↦ by
    have hu_icc : u ∈ Set.Icc 0 h := Set.Ioo_subset_Icc_self hu
    have hρ_pos : 0 < ρ₀ u 0 := (hnl u hu_icc).1 0
    have hφ_pos : 0 < φ₀ u 0 := hφ_pos_of_mem hu_icc
    have hderiv_ρ : HasDerivAt (fun τ ↦ ρ₀ τ 0)
        (φ₀ u 0 - (4 / Real.pi) * (Real.pi / 8 + u)) u := by
      have hd := hasDerivAt_pi.1 (hnl u hu_icc).2 (Sum.inl 0)
      dsimp only at hd
      rwa [nonlinearStateRhs_inl, unitSubsonicPipe_nonlinearDensityRhs_apply,
        max_eq_right hu.1.le] at hd
    have hderiv_φ₁ : HasDerivAt (fun τ ↦ φ₀ τ 0)
        (5 / 4 - ρ₀ u 0 - φ₀ u 0 * φ₀ u 0 / ρ₀ u 0) u := by
      have hd := hasDerivAt_pi.1 (hnl u hu_icc).2 (Sum.inr 0)
      rwa [nonlinearStateRhs_inr, unitSubsonicPipe_nonlinearFluxRhs_apply,
        abs_of_pos hφ_pos] at hd
    have hderiv_φ₂ : HasDerivAt (fun τ ↦ φ₀ τ 0)
        ((1 / 2) * (φ₀ u 0 - (4 / Real.pi) * (Real.pi / 8 + u))) u := by
      have hev : (fun τ ↦ φ₀ τ 0) =ᶠ[𝓝 u] fun τ ↦ (1 / 2 : ℝ) * ρ₀ τ 0 :=
        Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun τ hτ ↦ by
          dsimp; linarith [hφ_eq τ hτ]
      exact (hderiv_ρ.const_mul (1 / 2)).congr_of_eventuallyEq hev
    have hode := hderiv_φ₁.unique hderiv_φ₂
    rw [hφ_eq u hu] at hode
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hρne : ρ₀ u 0 ≠ 0 := hρ_pos.ne'
    field_simp at hode ⊢; linarith
  have hu_half : h / 2 ∈ Set.Ioo 0 h := ⟨half_pos hh, half_lt_self hh⟩
  have hu_icc : h / 2 ∈ Set.Icc 0 h := Set.Ioo_subset_Icc_self hu_half
  have hderiv_lin : HasDerivAt (fun τ ↦ ρ₀ τ 0) (4 / (3 * Real.pi)) (h / 2) := by
    have hev : (fun τ ↦ ρ₀ τ 0) =ᶠ[𝓝 (h / 2)] fun τ ↦ 1 + (4 / (3 * Real.pi)) * τ :=
      Filter.eventually_of_mem (Ioo_mem_nhds hu_half.1 hu_half.2) fun τ hτ ↦ hρ_eq τ hτ
    have hd : HasDerivAt (fun τ : ℝ ↦ 1 + (4 / (3 * Real.pi)) * τ)
        (4 / (3 * Real.pi)) (h / 2) := by
      have h1 := ((hasDerivAt_id (h / 2)).const_mul (4 / (3 * Real.pi))).const_add (1 : ℝ)
      rwa [mul_one] at h1
    exact hd.congr_of_eventuallyEq hev
  have hderiv_ode : HasDerivAt (fun τ ↦ ρ₀ τ 0)
      (φ₀ (h / 2) 0 - (4 / Real.pi) * (Real.pi / 8 + h / 2)) (h / 2) := by
    have hd := hasDerivAt_pi.1 (hnl (h / 2) hu_icc).2 (Sum.inl 0)
    dsimp only at hd
    rwa [nonlinearStateRhs_inl, unitSubsonicPipe_nonlinearDensityRhs_apply,
      max_eq_right hu_half.1.le] at hd
  have hcontra := hderiv_lin.unique hderiv_ode
  rw [hφ_eq (h / 2) hu_half, hρ_eq (h / 2) hu_half] at hcontra
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp at hcontra; nlinarith

private noncomputable def shiftedTraj {α : Type*} (t₁ : ℝ) (xBar : α) (x₀ : ℝ → α)
    (τ : ℝ) : α :=
  if τ ≤ t₁ then xBar else x₀ (τ - t₁)

private lemma hasDerivAt_piecewise_shift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f₀ rhs₀ : ℝ → X} {xBar : X} {t₁ h : ℝ}
    (hf₀_init : f₀ 0 = xBar) (hrhs₀_init : rhs₀ 0 = 0)
    (hf₀_deriv : ∀ u ∈ Set.Icc 0 h, HasDerivAt f₀ (rhs₀ u) u) (hh : 0 ≤ h)
    {τ : ℝ} (hτ_hi : t₁ ≤ τ → τ - t₁ ≤ h) :
    HasDerivAt (shiftedTraj t₁ xBar f₀) (if τ ≤ t₁ then 0 else rhs₀ (τ - t₁)) τ := by
  rcases lt_trichotomy τ t₁ with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    have hev : shiftedTraj t₁ xBar f₀ =ᶠ[𝓝 τ] fun _ ↦ xBar :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ ite_eq_left hs.le
    exact (hasDerivAt_const τ xBar).congr_of_eventuallyEq hev
  · rw [ite_eq_left le_rfl]
    have hIic : HasDerivWithinAt (shiftedTraj τ xBar f₀) 0 (Set.Iic τ) τ :=
      (hasDerivWithinAt_const τ (Set.Iic τ) xBar).congr
        (fun s hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
    have hIci : HasDerivWithinAt (shiftedTraj τ xBar f₀) 0 (Set.Ici τ) τ := by
      have hd_sub : HasDerivAt (fun s : ℝ ↦ s - τ) 1 τ := (hasDerivAt_id τ).sub_const τ
      have hs : HasDerivAt (f₀ ∘ fun s : ℝ ↦ s - τ) ((1 : ℝ) • (0 : X)) τ :=
        HasDerivAt.scomp τ
          (by rw [sub_self]; exact hrhs₀_init ▸ hf₀_deriv 0 ⟨le_rfl, hh⟩) hd_sub
      have hd_shift : HasDerivAt (fun s ↦ f₀ (s - τ)) 0 τ := by
        rwa [Function.comp_def, smul_zero] at hs
      refine hd_shift.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
      · rcases eq_or_lt_of_le hs with rfl | hs_gt
        · simp [shiftedTraj, hf₀_init]
        · exact ite_eq_right hs_gt.not_ge
      · simp [shiftedTraj, hf₀_init]
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := τ)]
    exact hIic.union hIci
  · rw [ite_eq_right hgt.not_ge]
    have hu : τ - t₁ ∈ Set.Icc 0 h := ⟨sub_nonneg.mpr hgt.le, hτ_hi hgt.le⟩
    have hd_shift : HasDerivAt (fun s ↦ f₀ (s - t₁)) (rhs₀ (τ - t₁)) τ := by
      have hd_sub : HasDerivAt (fun s : ℝ ↦ s - t₁) 1 τ := (hasDerivAt_id τ).sub_const t₁
      have hs : HasDerivAt (f₀ ∘ fun s : ℝ ↦ s - t₁) ((1 : ℝ) • rhs₀ (τ - t₁)) τ :=
        HasDerivAt.scomp τ (hf₀_deriv (τ - t₁) hu) hd_sub
      rwa [Function.comp_def, one_smul] at hs
    have hev : shiftedTraj t₁ xBar f₀ =ᶠ[𝓝 τ] fun s ↦ f₀ (s - t₁) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ ite_eq_right hs.not_ge
    exact hd_shift.congr_of_eventuallyEq hev

private lemma unitSubsonicPipe_shifted_solutions
    {t₁ h u₀ : ℝ} (ht₁ : 0 ≤ t₁) (hh : 0 < h) (hu₀ : u₀ ∈ Set.Icc 0 h)
    {ρ₀ ρLin₀ : ℝ → Fin 1 → ℝ} {φ₀ φLin₀ : ℝ → Fin 1 → ℝ}
    (hρ₀_init : ρ₀ 0 = unitSubsonicNomDensity) (hφ₀_init : φ₀ 0 = unitSubsonicNomFlux)
    (hρL₀_init : ρLin₀ 0 = unitSubsonicNomDensity) (hφL₀_init : φLin₀ 0 = unitSubsonicNomFlux)
    (hnl₀ : unitSubsonicPipeNetwork.IsInertialNonlinearODESolution ρ₀ φ₀
      (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply)
      (fun τ _ ↦ Real.pi / 8 + max 0 τ) (Set.Icc 0 h))
    (hl₀ : unitSubsonicPipeNetwork.IsInertialLinearODESolution
      unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) unitSubsonicNomSupply
      ρLin₀ φLin₀ (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply)
      (fun τ _ ↦ Real.pi / 8 + max 0 τ) (Set.Icc 0 h))
    (hrρ₀ : ∀ τ ∈ Set.Icc 0 h, ∀ j : Fin 1,
      |ρ₀ τ j - unitSubsonicNomDensity j| ≤ (1 / 4 : ℝ) * unitSubsonicNomDensity j)
    (hrφ₀ : ∀ τ ∈ Set.Icc 0 h, ∀ k : Fin 1,
      |φ₀ τ k - unitSubsonicNomFlux k| ≤ (1 / 4 : ℝ) * unitSubsonicNomFlux k) :
    let T := t₁ + u₀
    let w : ℝ → Fin 1 → ℝ := fun τ _ ↦ Real.pi / 8 + max 0 (τ - t₁)
    let γ : ℝ → ℝ := shiftedTraj t₁ 0 (fun _ ↦ 1 / 4)
    let ρ : ℝ → Fin 1 → ℝ := shiftedTraj t₁ unitSubsonicNomDensity ρ₀
    let φ : ℝ → Fin 1 → ℝ := shiftedTraj t₁ unitSubsonicNomFlux φ₀
    let ρLin : ℝ → Fin 1 → ℝ := shiftedTraj t₁ unitSubsonicNomDensity ρLin₀
    let φLin : ℝ → Fin 1 → ℝ := shiftedTraj t₁ unitSubsonicNomFlux φLin₀
    Continuous w ∧
    (∀ τ ∈ Set.Icc 0 T, 0 ≤ γ τ ∧ γ τ ≤ (1 / 4 : ℝ)) ∧
    IntervalIntegrable (fun τ ↦ γ τ ^ 2) volume 0 T ∧
    unitSubsonicPipeNetwork.IsInertialNonlinearODESolution ρ φ
      (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply) w (Set.Icc 0 T) ∧
    unitSubsonicPipeNetwork.IsInertialLinearODESolution
      unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) unitSubsonicNomSupply
      ρLin φLin (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply) w (Set.Icc 0 T) ∧
    (∀ τ ∈ Set.Icc 0 T, ∀ j : Fin 1,
      |ρ τ j - unitSubsonicNomDensity j| ≤ γ τ * unitSubsonicNomDensity j) ∧
    (∀ τ ∈ Set.Icc 0 T, ∀ k : Fin 1,
      |φ τ k - unitSubsonicNomFlux k| ≤ γ τ * unitSubsonicNomFlux k) := by
  let T := t₁ + u₀
  let w : ℝ → Fin 1 → ℝ := fun τ _ ↦ Real.pi / 8 + max 0 (τ - t₁)
  let γ : ℝ → ℝ := shiftedTraj t₁ 0 (fun _ ↦ 1 / 4)
  let ρ : ℝ → Fin 1 → ℝ := shiftedTraj t₁ unitSubsonicNomDensity ρ₀
  let φ : ℝ → Fin 1 → ℝ := shiftedTraj t₁ unitSubsonicNomFlux φ₀
  let ρLin : ℝ → Fin 1 → ℝ := shiftedTraj t₁ unitSubsonicNomDensity ρLin₀
  let φLin : ℝ → Fin 1 → ℝ := shiftedTraj t₁ unitSubsonicNomFlux φLin₀
  have hw_cont : Continuous w :=
    continuous_pi fun _ ↦ continuous_const.add
      (continuous_const.max (continuous_id.sub continuous_const))
  have hw_le : ∀ τ : ℝ, τ ≤ t₁ → w τ = unitSubsonicNomWithdrawal := fun τ hτ ↦ by
    ext j; simp [w, max_eq_left (sub_nonpos.mpr hτ)]
  have hw0 : (fun _ : Fin 1 ↦ Real.pi / 8 + max (0 : ℝ) 0) = unitSubsonicNomWithdrawal := by
    ext j; simp
  have hγ_bounds : ∀ τ ∈ Set.Icc 0 T, 0 ≤ γ τ ∧ γ τ ≤ (1 / 4 : ℝ) := fun τ _ ↦ by
    dsimp only [γ, shiftedTraj]; split_ifs <;> norm_num
  have hγ_sq_int : IntervalIntegrable (fun τ ↦ γ τ ^ 2) volume 0 T := by
    have h1 : IntervalIntegrable (fun τ ↦ γ τ ^ 2) volume 0 t₁ :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun τ hτ ↦ by
        rw [Set.uIoo_of_le ht₁] at hτ; simp [γ, shiftedTraj, hτ.2.le]
    have h2 : IntervalIntegrable (fun τ ↦ γ τ ^ 2) volume t₁ T :=
      (intervalIntegrable_const (c := (1 / 16 : ℝ))).congr_uIoo fun τ hτ ↦ by
        rw [Set.uIoo_of_le (by dsimp only [T]; linarith [hu₀.1])] at hτ
        dsimp only [γ, shiftedTraj]; rw [ite_eq_right hτ.1.not_ge]; norm_num
    exact h1.trans h2
  have hnl : unitSubsonicPipeNetwork.IsInertialNonlinearODESolution ρ φ
      (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply) w (Set.Icc 0 T) := by
    intro τ hτ
    refine ⟨fun j ↦ ?_, ?_⟩
    · dsimp only [ρ, shiftedTraj]; split_ifs with hle
      · simp
      · exact (hnl₀ (τ - t₁) ⟨by linarith, by linarith [hτ.2, hu₀.2]⟩).1 j
    · have hfun : (fun s ↦ Sum.elim (ρ s) (φ s)) = shiftedTraj t₁
          (Sum.elim unitSubsonicNomDensity unitSubsonicNomFlux)
          (fun u ↦ Sum.elim (ρ₀ u) (φ₀ u)) :=
        funext fun s ↦ by dsimp only [ρ, φ, shiftedTraj]; split_ifs <;> rfl
      have hrhs_eq :
          (if τ ≤ t₁ then 0 else unitSubsonicPipeNetwork.nonlinearStateRhs
              (ρ₀ (τ - t₁)) (φ₀ (τ - t₁)) (fun _ ↦ 1) unitSubsonicNomSupply
              (fun _ ↦ Real.pi / 8 + max 0 (τ - t₁))) =
            unitSubsonicPipeNetwork.nonlinearStateRhs
              (ρ τ) (φ τ) (fun _ ↦ 1) unitSubsonicNomSupply (w τ) := by
        split_ifs with hle
        · simp only [ρ, φ, shiftedTraj, ite_eq_left hle]
          rw [hw_le τ hle, unitSubsonicPipe_nonlinearStateRhs_nom_eq_zero]
        · simp only [ρ, φ, shiftedTraj, w, ite_eq_right hle]
      rw [hfun, ← hrhs_eq]
      refine hasDerivAt_piecewise_shift
        (by simp [hρ₀_init, hφ₀_init])
        (by
          dsimp only
          rw [hρ₀_init, hφ₀_init, hw0, unitSubsonicPipe_nonlinearStateRhs_nom_eq_zero])
        (fun u hu ↦ (hnl₀ u hu).2) hh.le fun _ ↦ by linarith [hτ.2, hu₀.2]
  have hl : unitSubsonicPipeNetwork.IsInertialLinearODESolution
      unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) unitSubsonicNomSupply
      ρLin φLin (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply) w (Set.Icc 0 T) := by
    intro τ hτ
    have hfun : (fun s ↦ Sum.elim (ρLin s) (φLin s)) = shiftedTraj t₁
        (Sum.elim unitSubsonicNomDensity unitSubsonicNomFlux)
        (fun u ↦ Sum.elim (ρLin₀ u) (φLin₀ u)) :=
      funext fun s ↦ by dsimp only [ρLin, φLin, shiftedTraj]; split_ifs <;> rfl
    have hrhs_eq :
        (if τ ≤ t₁ then 0 else unitSubsonicPipeNetwork.linearStateRhs
            unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) unitSubsonicNomSupply
            (ρLin₀ (τ - t₁)) (φLin₀ (τ - t₁))
            (fun _ ↦ 1) unitSubsonicNomSupply (fun _ ↦ Real.pi / 8 + max 0 (τ - t₁))) =
          unitSubsonicPipeNetwork.linearStateRhs
            unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) unitSubsonicNomSupply
            (ρLin τ) (φLin τ) (fun _ ↦ 1) unitSubsonicNomSupply (w τ) := by
      split_ifs with hle
      · simp only [ρLin, φLin, shiftedTraj, ite_eq_left hle]
        rw [hw_le τ hle, unitSubsonicPipe_linearStateRhs_nom_eq_zero]
      · simp only [ρLin, φLin, shiftedTraj, w, ite_eq_right hle]
    rw [hfun, ← hrhs_eq]
    refine hasDerivAt_piecewise_shift
      (by simp [hρL₀_init, hφL₀_init])
      (by
        dsimp only
        rw [hρL₀_init, hφL₀_init, hw0, unitSubsonicPipe_linearStateRhs_nom_eq_zero])
      (fun u hu ↦ hl₀ u hu) hh.le fun _ ↦ by linarith [hτ.2, hu₀.2]
  refine ⟨hw_cont, hγ_bounds, hγ_sq_int, hnl, hl, fun τ hτ j ↦ ?_, fun τ hτ k ↦ ?_⟩
  · dsimp only [ρ, γ, shiftedTraj]; split_ifs with hle
    · simp
    · exact hrρ₀ (τ - t₁) ⟨by linarith, by linarith [hτ.2, hu₀.2]⟩ j
  · dsimp only [φ, γ, shiftedTraj]; split_ifs with hle
    · simp
    · exact hrφ₀ (τ - t₁) ⟨by linarith, by linarith [hτ.2, hu₀.2]⟩ k

private lemma unitSubsonicPipe_shifted_integral_bound₁
    {t₁ h u₀ K α M_r : ℝ} (ht₁ : 0 ≤ t₁) (hu₀_nonneg : 0 ≤ u₀) (hu₀_le : u₀ ≤ h)
    (hK : 0 < K) (hα : 0 < α) (hM_r : 0 ≤ M_r)
    (hexp_decay : ∀ t : ℝ, 0 ≤ t →
      (open scoped Matrix.Norms.Operator in
        ‖NormedSpace.exp (t • unitSubsonicPipeNetwork.stateMatrix
          unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1))‖ ≤ K * Real.exp (-α * t)))
    {ρ₀ : ℝ → Fin 1 → ℝ} {φ₀ : ℝ → Fin 1 → ℝ}
    (hρ₀_init : ρ₀ 0 = unitSubsonicNomDensity) (hφ₀_init : φ₀ 0 = unitSubsonicNomFlux)
    (hnl₀ : unitSubsonicPipeNetwork.IsInertialNonlinearODESolution ρ₀ φ₀
      (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply)
      (fun τ _ ↦ Real.pi / 8 + max 0 τ) (Set.Icc 0 h))
    (hrem_bound : ∀ τ ∈ Set.Icc t₁ (t₁ + u₀),
      ‖unitSubsonicPipeNetwork.stateErrorRemainder
        unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) unitSubsonicNomSupply
        (shiftedTraj t₁ unitSubsonicNomDensity ρ₀ τ)
        (shiftedTraj t₁ unitSubsonicNomFlux φ₀ τ)‖ ≤ M_r) :
    (open scoped Matrix.Norms.Operator in
      ∫ τ in (0 : ℝ)..(t₁ + u₀),
        ‖NormedSpace.exp (τ • unitSubsonicPipeNetwork.stateMatrix
            unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1)) *ᵥ
          unitSubsonicPipeNetwork.stateErrorRemainder
            unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) unitSubsonicNomSupply
            (shiftedTraj t₁ unitSubsonicNomDensity ρ₀ τ)
            (shiftedTraj t₁ unitSubsonicNomFlux φ₀ τ)‖) ≤
      (u₀ * K * M_r) * Real.exp (-α * t₁) := by
  open scoped Matrix.Norms.Operator in
  let ρBar := unitSubsonicNomDensity
  let φBar := unitSubsonicNomFlux
  let A := unitSubsonicPipeNetwork.stateMatrix ρBar φBar (fun _ ↦ 1)
  let ρ := shiftedTraj t₁ ρBar ρ₀
  let φ := shiftedTraj t₁ φBar φ₀
  let f₁ : ℝ → ℝ := fun τ ↦
    ‖NormedSpace.exp (τ • A) *ᵥ unitSubsonicPipeNetwork.stateErrorRemainder
      ρBar φBar (fun _ ↦ 1) unitSubsonicNomSupply (ρ τ) (φ τ)‖
  change ∫ τ in (0 : ℝ)..(t₁ + u₀), f₁ τ ≤ (u₀ * K * M_r) * Real.exp (-α * t₁)
  have hrem_nom : unitSubsonicPipeNetwork.stateErrorRemainder
      ρBar φBar (fun _ ↦ 1) unitSubsonicNomSupply ρBar φBar = 0 := by
    have h := unitSubsonicPipeNetwork.nonlinearStateRhs_sub_linearStateRhs
      ρBar φBar (fun _ ↦ 1) unitSubsonicNomSupply ρBar ρBar φBar φBar unitSubsonicNomWithdrawal
    rw [unitSubsonicPipe_nonlinearStateRhs_nom_eq_zero,
      unitSubsonicPipe_linearStateRhs_nom_eq_zero, sub_self, stateError_self,
      Matrix.mulVec_zero, zero_add] at h
    exact h.symm
  have hf₁_zero : ∀ τ ∈ Set.Icc 0 t₁, f₁ τ = 0 := fun τ hτ ↦ by
    simp [f₁, ρ, φ, shiftedTraj, hτ.2, hrem_nom]
  have hf₁_int₁ : IntervalIntegrable f₁ volume 0 t₁ :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun τ hτ ↦ by
      rw [Set.uIoo_of_le ht₁] at hτ
      exact (hf₁_zero τ ⟨hτ.1.le, hτ.2.le⟩).symm
  have hI₁_zero : ∫ τ in (0 : ℝ)..t₁, f₁ τ = 0 := by
    rw [intervalIntegral.integral_congr (fun τ hτ ↦ hf₁_zero τ (Set.uIcc_of_le ht₁ ▸ hτ)),
      intervalIntegral.integral_zero]
  let g₁ : ℝ → ℝ := fun τ ↦
    ‖NormedSpace.exp (τ • A) *ᵥ unitSubsonicPipeNetwork.stateErrorRemainder
      ρBar φBar (fun _ ↦ 1) unitSubsonicNomSupply (ρ₀ (τ - t₁)) (φ₀ (τ - t₁))‖
  have hg₁_cont : ContinuousOn g₁ (Set.Icc t₁ (t₁ + u₀)) := by
    have hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 h) := continuousOn_pi.mpr fun j τ hτ ↦
      (hasDerivAt_pi.1 (hnl₀ τ hτ).2 (Sum.inl j)).continuousAt.continuousWithinAt
    have hφ₀_cont : ContinuousOn φ₀ (Set.Icc 0 h) := continuousOn_pi.mpr fun k τ hτ ↦
      (hasDerivAt_pi.1 (hnl₀ τ hτ).2 (Sum.inr k)).continuousAt.continuousWithinAt
    have hr₀_cont : ContinuousOn (fun u ↦ unitSubsonicPipeNetwork.stateErrorRemainder
        ρBar φBar (fun _ ↦ 1) unitSubsonicNomSupply (ρ₀ u) (φ₀ u)) (Set.Icc 0 h) :=
      unitSubsonicPipeNetwork.continuousOn_stateErrorRemainder ρBar φBar (fun _ ↦ 1)
        unitSubsonicNomSupply (fun u hu ↦ (hnl₀ u hu).1) hρ₀_cont hφ₀_cont
    have hr_shift_cont : ContinuousOn (fun τ ↦ unitSubsonicPipeNetwork.stateErrorRemainder
        ρBar φBar (fun _ ↦ 1) unitSubsonicNomSupply (ρ₀ (τ - t₁)) (φ₀ (τ - t₁)))
        (Set.Icc t₁ (t₁ + u₀)) :=
      hr₀_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hexp_cont : Continuous (fun τ : ℝ ↦ NormedSpace.exp (τ • A)) :=
      Matrix.continuous_exp_smul A
    have hmul_cont : ContinuousOn (fun τ : ℝ ↦ NormedSpace.exp (τ • A) *ᵥ
        unitSubsonicPipeNetwork.stateErrorRemainder
          ρBar φBar (fun _ ↦ 1) unitSubsonicNomSupply (ρ₀ (τ - t₁)) (φ₀ (τ - t₁)))
        (Set.Icc t₁ (t₁ + u₀)) := by
      refine continuousOn_pi.mpr fun u ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact continuousOn_sum_univ fun v ↦
        ((continuous_apply v).comp ((continuous_apply u).comp hexp_cont)).continuousOn.mul
          ((continuous_apply v).comp_continuousOn hr_shift_cont)
    exact continuous_norm.comp_continuousOn hmul_cont
  have hf₁_eq_g₁ : ∀ τ ∈ Set.Icc t₁ (t₁ + u₀), f₁ τ = g₁ τ := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.1 with rfl | hgt
    · dsimp only [f₁, g₁, ρ, φ, shiftedTraj]
      rw [ite_eq_left le_rfl, ite_eq_left le_rfl, sub_self, hρ₀_init, hφ₀_init]
    · simp [f₁, g₁, ρ, φ, shiftedTraj, hgt.not_ge]
  have hf₁_int₂ : IntervalIntegrable f₁ volume t₁ (t₁ + u₀) :=
    (hg₁_cont.intervalIntegrable_of_Icc (by linarith)).congr_uIoo fun τ hτ ↦ by
      rw [Set.uIoo_of_le (by linarith)] at hτ
      exact (hf₁_eq_g₁ τ (Set.Ioo_subset_Icc_self hτ)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hf₁_int₁ hf₁_int₂, hI₁_zero, zero_add]
  have hmono :
      ∫ τ in t₁..(t₁ + u₀), f₁ τ ≤ ∫ _ in t₁..(t₁ + u₀), (K * M_r * Real.exp (-α * t₁)) :=
    intervalIntegral.integral_mono_on (by linarith) hf₁_int₂ intervalIntegrable_const
      fun τ hτ ↦ by
        calc f₁ τ
            ≤ ‖NormedSpace.exp (τ • A)‖ *
                ‖unitSubsonicPipeNetwork.stateErrorRemainder
                  ρBar φBar (fun _ ↦ 1) unitSubsonicNomSupply (ρ τ) (φ τ)‖ :=
              Matrix.linfty_opNorm_mulVec _ _
          _ ≤ (K * Real.exp (-α * τ)) * M_r :=
              mul_le_mul (hexp_decay τ (ht₁.trans hτ.1)) (hrem_bound τ hτ)
                (norm_nonneg _) (by positivity)
          _ ≤ (K * Real.exp (-α * t₁)) * M_r := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK.le) hM_r
              exact Real.exp_le_exp.mpr (by nlinarith [hτ.1])
          _ = K * M_r * Real.exp (-α * t₁) := by ring
  calc ∫ τ in t₁..(t₁ + u₀), f₁ τ
      ≤ ∫ _ in t₁..(t₁ + u₀), (K * M_r * Real.exp (-α * t₁)) := hmono
    _ = (u₀ * K * M_r) * Real.exp (-α * t₁) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma unitSubsonicPipe_shifted_integral_bound₂
    {t₁ u₀ K α c : ℝ} (ht₁ : 0 ≤ t₁) (hu₀_nonneg : 0 ≤ u₀)
    (hK : 0 < K) (hα : 0 < α) (hc : 0 ≤ c)
    (hexp_decay : ∀ t : ℝ, 0 ≤ t →
      (open scoped Matrix.Norms.Operator in
        ‖NormedSpace.exp (t • unitSubsonicPipeNetwork.stateMatrix
          unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1))‖ ≤ K * Real.exp (-α * t))) :
    (open scoped Matrix.Norms.Operator in
      c * ∫ τ in (0 : ℝ)..(t₁ + u₀),
        shiftedTraj t₁ 0 (fun _ ↦ 1 / 4) τ ^ 2 *
          ‖NormedSpace.exp (τ • unitSubsonicPipeNetwork.stateMatrix
            unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1))‖) ≤
      (c * u₀ * (1 / 16 : ℝ) * K) * Real.exp (-α * t₁) := by
  open scoped Matrix.Norms.Operator in
  let A := unitSubsonicPipeNetwork.stateMatrix
    unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1)
  let γ : ℝ → ℝ := shiftedTraj t₁ 0 (fun _ ↦ 1 / 4)
  let f₂ : ℝ → ℝ := fun τ ↦ γ τ ^ 2 * ‖NormedSpace.exp (τ • A)‖
  change c * ∫ τ in (0 : ℝ)..(t₁ + u₀), f₂ τ ≤ (c * u₀ * (1 / 16 : ℝ) * K) * Real.exp (-α * t₁)
  have hf₂_zero : ∀ τ ∈ Set.Icc 0 t₁, f₂ τ = 0 := fun τ hτ ↦ by
    simp [f₂, γ, shiftedTraj, hτ.2]
  have hf₂_int₁ : IntervalIntegrable f₂ volume 0 t₁ :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun τ hτ ↦ by
      rw [Set.uIoo_of_le ht₁] at hτ
      exact (hf₂_zero τ ⟨hτ.1.le, hτ.2.le⟩).symm
  have hI₂_zero : ∫ τ in (0 : ℝ)..t₁, f₂ τ = 0 := by
    rw [intervalIntegral.integral_congr (fun τ hτ ↦ hf₂_zero τ (Set.uIcc_of_le ht₁ ▸ hτ)),
      intervalIntegral.integral_zero]
  have hf₂_int₂ : IntervalIntegrable f₂ volume t₁ (t₁ + u₀) := by
    have hcont : Continuous (fun τ : ℝ ↦ (1 / 16 : ℝ) * ‖NormedSpace.exp (τ • A)‖) :=
      continuous_const.mul (continuous_norm.comp (Matrix.continuous_exp_smul A))
    refine (hcont.intervalIntegrable t₁ (t₁ + u₀)).congr_uIoo fun τ hτ ↦ ?_
    rw [Set.uIoo_of_le (by linarith)] at hτ
    dsimp only [f₂, γ, shiftedTraj]
    rw [ite_eq_right hτ.1.not_ge]; norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals hf₂_int₁ hf₂_int₂, hI₂_zero, zero_add]
  have hmono : ∫ τ in t₁..(t₁ + u₀), f₂ τ ≤
      ∫ _ in t₁..(t₁ + u₀), ((1 / 16 : ℝ) * K * Real.exp (-α * t₁)) :=
    intervalIntegral.integral_mono_on (by linarith) hf₂_int₂ intervalIntegrable_const
      fun τ hτ ↦ by
        have hγ_sq : γ τ ^ 2 ≤ 1 / 16 := by
          dsimp only [γ, shiftedTraj]; split_ifs <;> norm_num
        calc f₂ τ
            ≤ (1 / 16 : ℝ) * ‖NormedSpace.exp (τ • A)‖ :=
              mul_le_mul_of_nonneg_right hγ_sq (norm_nonneg _)
          _ ≤ (1 / 16 : ℝ) * (K * Real.exp (-α * τ)) :=
              mul_le_mul_of_nonneg_left (hexp_decay τ (ht₁.trans hτ.1)) (by norm_num)
          _ ≤ (1 / 16 : ℝ) * (K * Real.exp (-α * t₁)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK.le) (by norm_num)
              exact Real.exp_le_exp.mpr (by nlinarith [hτ.1])
          _ = (1 / 16 : ℝ) * K * Real.exp (-α * t₁) := by ring
  calc c * ∫ τ in t₁..(t₁ + u₀), f₂ τ
      ≤ c * ∫ _ in t₁..(t₁ + u₀), ((1 / 16 : ℝ) * K * Real.exp (-α * t₁)) :=
        mul_le_mul_of_nonneg_left hmono hc
    _ = (c * u₀ * (1 / 16 : ℝ) * K) * Real.exp (-α * t₁) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Strict counterexample to the literal printed `exp (τ • A)` convolution kernel in
`\eqref{eq:tight_error_bound}` (`autosam.tex:569`) and `\eqref{eq:tv_bound}`
(`autosam.tex:606, 617`): for every constant `c > 0`, there exist `T > 0`, `t ∈ [0, T]`, a
continuous withdrawal profile `w`, a nonnegative variation envelope `0 ≤ γ(τ) ≤ 1 / 4`, and exact
nonlinear and linearized IVP solutions starting at the subsonic nominal equilibrium on
`unitSubsonicPipeNetwork` that violate both literal `exp (τ • A)` bounds strictly at `t`. -/
theorem exists_counterexample_literal_timeVarying_error_bound
    {c : ℝ} (hc : 0 < c) :
    ∃ T > (0 : ℝ), ∃ t ∈ Set.Icc (0 : ℝ) T,
      ∃ (w : ℝ → Fin 1 → ℝ) (γ : ℝ → ℝ) (ρ ρLin : ℝ → Fin 1 → ℝ) (φ φLin : ℝ → Fin 1 → ℝ),
        Continuous w ∧
        (∀ τ ∈ Set.Icc 0 T, 0 ≤ γ τ ∧ γ τ ≤ (1 / 4 : ℝ)) ∧
        IntervalIntegrable (fun τ ↦ γ τ ^ 2) volume 0 t ∧
        unitSubsonicPipeNetwork.IsInertialNonlinearODESolution ρ φ
          (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply) w (Set.Icc 0 T) ∧
        unitSubsonicPipeNetwork.IsInertialLinearODESolution
          unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) unitSubsonicNomSupply
          ρLin φLin (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply) w (Set.Icc 0 T) ∧
        ρ 0 = unitSubsonicNomDensity ∧ φ 0 = unitSubsonicNomFlux ∧
        ρLin 0 = unitSubsonicNomDensity ∧ φLin 0 = unitSubsonicNomFlux ∧
        (∀ τ ∈ Set.Icc 0 T, ∀ j : Fin 1,
          |ρ τ j - unitSubsonicNomDensity j| ≤ γ τ * unitSubsonicNomDensity j) ∧
        (∀ τ ∈ Set.Icc 0 T, ∀ k : Fin 1,
          |φ τ k - unitSubsonicNomFlux k| ≤ γ τ * unitSubsonicNomFlux k) ∧
        (open scoped Matrix.Norms.Operator in
          (∫ τ in (0 : ℝ)..t,
            ‖NormedSpace.exp (τ • unitSubsonicPipeNetwork.stateMatrix
                unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1)) *ᵥ
              unitSubsonicPipeNetwork.stateErrorRemainder
                unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) unitSubsonicNomSupply
                (ρ τ) (φ τ)‖) <
            ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖) ∧
        (open scoped Matrix.Norms.Operator in
          c * (∫ τ in (0 : ℝ)..t,
            γ τ ^ 2 * ‖NormedSpace.exp (τ • unitSubsonicPipeNetwork.stateMatrix
              unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1))‖) <
            ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖) := by
  let ρBar : Fin 1 → ℝ := unitSubsonicNomDensity
  let φBar : Fin 1 → ℝ := unitSubsonicNomFlux
  let w₀ : ℝ → Fin 1 → ℝ := fun τ _ ↦ Real.pi / 8 + max 0 τ
  have hw₀ : Continuous w₀ :=
    continuous_pi fun _ ↦ continuous_const.add (continuous_const.max continuous_id)
  obtain ⟨h, hh, ρ₀, ρLin₀, φ₀, φLin₀, hρ₀_init, hφ₀_init, hρL₀_init, hφL₀_init,
      hnl₀, hl₀, hrρ₀, hrφ₀, _⟩ :=
    unitSubsonicPipeNetwork.exists_ivp_solutions_stateError_norm_le_uniform
      (ρBar := ρBar) (fun _ ↦ by dsimp only [ρBar]; simp)
      (φBar := φBar) (fun _ ↦ by dsimp only [φBar]; simp only [unitSubsonicNomFlux_apply]; norm_num)
      (fun _ ↦ 1) unitSubsonicNomSupply hw₀ (κ := 1 / 4) (by norm_num) (by norm_num)
      (ρ₀ := ρBar) (φ₀ := φBar)
      (fun _ ↦ by dsimp only [ρBar]; simp)
      (fun _ ↦ by dsimp only [φBar]; simp only [unitSubsonicNomFlux_apply]; norm_num)
  obtain ⟨u₀, hu₀_icc, hE₀⟩ := exists_stateError_pos_unitSubsonicPipe_step hh hnl₀ hl₀
    fun u hu ↦ hrφ₀ u hu 0
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0; subst h0
    simp [hρ₀_init, hφ₀_init, hρL₀_init, hφL₀_init] at hE₀
  have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀_icc.1 hu₀_ne.symm
  let E₀ : ℝ := ‖stateError (ρ₀ u₀) (ρLin₀ u₀) (φ₀ u₀) (φLin₀ u₀)‖
  obtain ⟨K, α, hK, hα, hexp_decay⟩ :=
    exists_linfty_opNorm_exp_decay_of_isHurwitzStable isHurwitzStable_unitSubsonicPipe_stateMatrix
  open scoped Matrix.Norms.Operator in
  let M_r : ℝ :=
    ((4 * ‖unitSubsonicPipeNetwork.nominalAlpha ρBar φBar‖ * ‖ρBar‖) * (1 / 4 : ℝ) ^ 2) /
        (1 - (1 / 4 : ℝ)) ^ 2 +
      ((2 * ‖unitSubsonicPipeNetwork.nominalBeta ρBar φBar‖ * ‖φBar‖) * (1 / 4 : ℝ) ^ 2) /
        (1 - (1 / 4 : ℝ))
  have hM_r_nonneg : 0 ≤ M_r := by dsimp only [M_r]; positivity
  let C_const : ℝ := u₀ * K * M_r + c * u₀ * (1 / 16 : ℝ) * K
  have hC_pos : 0 < C_const := by
    have h1 : 0 ≤ u₀ * K * M_r := by positivity
    have h2 : 0 < c * u₀ * (1 / 16 : ℝ) * K := by positivity
    dsimp only [C_const]; linarith
  obtain ⟨M_exp, hM_exp⟩ := Filter.eventually_atBot.mp
    (Real.tendsto_exp_atBot.eventually (gt_mem_nhds (div_pos hE₀ hC_pos)))
  let t₁ : ℝ := max 1 (-M_exp / α)
  have ht₁_nonneg : 0 ≤ t₁ := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le
  have hexp_t₁ : C_const * Real.exp (-α * t₁) < E₀ := by
    have hle : -α * t₁ ≤ M_exp := by
      have h2 : α * (-M_exp / α) ≤ α * t₁ := mul_le_mul_of_nonneg_left (le_max_right _ _) hα.le
      rw [mul_div_cancel₀ _ hα.ne'] at h2; linarith
    calc C_const * Real.exp (-α * t₁)
        < C_const * (E₀ / C_const) := mul_lt_mul_of_pos_left (hM_exp (-α * t₁) hle) hC_pos
      _ = E₀ := mul_div_cancel₀ _ hC_pos.ne'
  obtain ⟨hw_cont, hγ_bounds, hγ_sq_int, hnl, hl, hbox_ρ, hbox_φ⟩ :=
    unitSubsonicPipe_shifted_solutions ht₁_nonneg hh hu₀_icc
      hρ₀_init hφ₀_init hρL₀_init hφL₀_init hnl₀ hl₀ hrρ₀ hrφ₀
  let T : ℝ := t₁ + u₀
  let w : ℝ → Fin 1 → ℝ := fun τ _ ↦ Real.pi / 8 + max 0 (τ - t₁)
  let γ : ℝ → ℝ := shiftedTraj t₁ 0 (fun _ ↦ 1 / 4)
  let ρ : ℝ → Fin 1 → ℝ := shiftedTraj t₁ ρBar ρ₀
  let φ : ℝ → Fin 1 → ℝ := shiftedTraj t₁ φBar φ₀
  let ρLin : ℝ → Fin 1 → ℝ := shiftedTraj t₁ ρBar ρLin₀
  let φLin : ℝ → Fin 1 → ℝ := shiftedTraj t₁ φBar φLin₀
  have hrem_bound : ∀ τ ∈ Set.Icc t₁ T,
      ‖unitSubsonicPipeNetwork.stateErrorRemainder
        ρBar φBar (fun _ ↦ 1) unitSubsonicNomSupply (ρ τ) (φ τ)‖ ≤ M_r := by
    intro τ hτ
    have hτ_icc : τ ∈ Set.Icc 0 T := ⟨ht₁_nonneg.trans hτ.1, hτ.2⟩
    exact unitSubsonicPipeNetwork.stateErrorRemainder_norm_le
      (ρBar := ρBar) (fun _ ↦ by dsimp only [ρBar]; simp)
      (φBar := φBar) (fun _ ↦ by dsimp only [φBar]; simp only [unitSubsonicNomFlux_apply]; norm_num)
      (fun _ ↦ 1) unitSubsonicNomSupply (ρ := ρ τ) (φ := φ τ) (γ := 1 / 4)
      (by norm_num) (by norm_num)
      (fun j ↦ (hbox_ρ τ hτ_icc j).trans
        (mul_le_mul_of_nonneg_right (hγ_bounds τ hτ_icc).2 (by simp)))
      (fun k ↦ (hbox_φ τ hτ_icc k).trans
        (mul_le_mul_of_nonneg_right (hγ_bounds τ hτ_icc).2
          (by simp only [unitSubsonicNomFlux_apply]; norm_num)))
  have hb₁ := unitSubsonicPipe_shifted_integral_bound₁ ht₁_nonneg hu₀_pos.le hu₀_icc.2
    hK hα hM_r_nonneg hexp_decay hρ₀_init hφ₀_init hnl₀ hrem_bound
  have hb₂ := unitSubsonicPipe_shifted_integral_bound₂ (c := c)
    ht₁_nonneg hu₀_pos.le hK hα hc.le hexp_decay
  have hbound₁ :
      (open scoped Matrix.Norms.Operator in
        ∫ τ in (0 : ℝ)..T,
          ‖NormedSpace.exp (τ • unitSubsonicPipeNetwork.stateMatrix
              ρBar φBar (fun _ ↦ 1)) *ᵥ
            unitSubsonicPipeNetwork.stateErrorRemainder
              ρBar φBar (fun _ ↦ 1) unitSubsonicNomSupply (ρ τ) (φ τ)‖) < E₀ := by
    open scoped Matrix.Norms.Operator in
    refine hb₁.trans_lt ((mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)).trans_lt hexp_t₁)
    dsimp only [C_const]; linarith [show 0 ≤ c * u₀ * (1 / 16 : ℝ) * K by positivity]
  have hbound₂ :
      (open scoped Matrix.Norms.Operator in
        c * ∫ τ in (0 : ℝ)..T, γ τ ^ 2 *
          ‖NormedSpace.exp (τ • unitSubsonicPipeNetwork.stateMatrix
            ρBar φBar (fun _ ↦ 1))‖) < E₀ := by
    open scoped Matrix.Norms.Operator in
    refine hb₂.trans_lt ((mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)).trans_lt hexp_t₁)
    dsimp only [C_const]; linarith [show 0 ≤ u₀ * K * M_r by positivity]
  have hT_pos : 0 < T := by dsimp only [T]; linarith
  have hE_at_T : ‖stateError (ρ T) (ρLin T) (φ T) (φLin T)‖ = E₀ := by
    have hnot : ¬ T ≤ t₁ := by dsimp only [T]; linarith
    have hTu : T - t₁ = u₀ := by dsimp only [T]; ring
    simp [ρ, φ, ρLin, φLin, shiftedTraj, hnot, hTu, E₀]
  exact ⟨T, hT_pos, T, ⟨hT_pos.le, le_rfl⟩, w, γ, ρ, ρLin, φ, φLin, hw_cont,
    hγ_bounds, hγ_sq_int, hnl, hl,
    by dsimp only [ρ, shiftedTraj]; rw [ite_eq_left ht₁_nonneg],
    by dsimp only [φ, shiftedTraj]; rw [ite_eq_left ht₁_nonneg],
    by dsimp only [ρLin, shiftedTraj]; rw [ite_eq_left ht₁_nonneg],
    by dsimp only [φLin, shiftedTraj]; rw [ite_eq_left ht₁_nonneg],
    hbox_ρ, hbox_φ, hE_at_T ▸ hbound₁, hE_at_T ▸ hbound₂⟩

end LiteralConvolutionCounterexample

end GasNetwork

end Papers.arxiv_2305_06658
