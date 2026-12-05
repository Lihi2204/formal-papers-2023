module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Coccolo, Miguel A. F. Sanjuán,
   "Nonlinear delayed forcing drives a non-delayed Duffing oscillator", arXiv:2309.07512,
   https://arxiv.org/abs/2309.07512, DOI: https://doi.org/10.1016/j.cnsns.2023.107635. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DelayedCharacteristic
public import Papers.arxiv_2309_07512.CoupledDuffing

/-!
# State-Space Dimension Obstruction and Non-Synchronization of Coupled Duffing Oscillators

Formalization of the infinite- vs finite-dimensional state-space obstruction (Sections 1 and 6),
asymptotic synchronization criterion (`eq:5`), non-existence of identical and asymptotic
synchronization for non-origin driver trajectories across all coupling constants `C`, and
quantitative steady-state separation bounds (Section 3) for Mattia Coccolo and Miguel A. F.
Sanjuán, *Nonlinear delayed forcing drives a non-delayed Duffing oscillator* (`arXiv:2309.07512`,
DOI `10.1016/j.cnsns.2023.107635`).

## Main declarations

* History spaces & dimension obstruction: `Papers.arxiv_2309_07512.DriverHistorySpace`,
  `Papers.arxiv_2309_07512.DriverPhaseHistorySpace`,
  `Papers.arxiv_2309_07512.not_finiteDimensional_driverHistorySpace`,
  `Papers.arxiv_2309_07512.not_finiteDimensional_driverPhaseHistorySpace`,
  `Papers.arxiv_2309_07512.no_stateSpace_equiv_driverHistorySpace`,
  `Papers.arxiv_2309_07512.no_stateSpace_equiv_driverPhaseHistorySpace`,
  `Papers.arxiv_2309_07512.nonempty_linearEquiv_driverPhaseHistorySpace_zero`.
* Synchronization notions: `Papers.arxiv_2309_07512.IsAsymptoticallySynchronized`,
  `Papers.arxiv_2309_07512.isAsymptoticallySynchronized_def`,
  `Papers.arxiv_2309_07512.isAsymptoticallySynchronized_iff`,
  `Papers.arxiv_2309_07512.isAsymptoticallySynchronized_iff_tendsto_sub_zero`,
  `Papers.arxiv_2309_07512.IsIdenticallySynchronizedFrom`,
  `Papers.arxiv_2309_07512.isIdenticallySynchronizedFrom_def`,
  `Papers.arxiv_2309_07512.isIdenticallySynchronizedFrom_iff`,
  `Papers.arxiv_2309_07512.IsIdenticallySynchronizedFrom.isAsymptoticallySynchronized`.
* Analytical non-synchronization theorems:
  `Papers.arxiv_2309_07512.eq_zero_delay_of_isIdenticallySynchronizedFrom`,
  `Papers.arxiv_2309_07512.not_isIdenticallySynchronizedFrom_of_driverConstHistory`,
  `Papers.arxiv_2309_07512.not_isIdenticallySynchronizedFrom_of_eventually_ne_zero`,
  `Papers.arxiv_2309_07512.not_isAsymptoticallySynchronized_of_singleWell_bounded`,
  `Papers.arxiv_2309_07512.not_isAsymptoticallySynchronized_of_tendsto_nonzero`,
  `Papers.arxiv_2309_07512.not_isAsymptoticallySynchronized_paper_steady_driver`.
* Steady-state gap & witnesses: `Papers.arxiv_2309_07512.steadyState_gap_bounds`,
  `Papers.arxiv_2309_07512.exists_synchronization_obstruction_witnesses`.

## Source correspondence

- Compiled TeX source (`Coccolo_Sanjuan_review_1.tex`, strictly before `\end{document}`):
  - State-space dimension obstruction (Sec. 1 & Sec. 6):
    `Papers.arxiv_2309_07512.DriverHistorySpace`, `Papers.arxiv_2309_07512.DriverPhaseHistorySpace`,
    `Papers.arxiv_2309_07512.not_finiteDimensional_driverHistorySpace`,
    `Papers.arxiv_2309_07512.not_finiteDimensional_driverPhaseHistorySpace`,
    `Papers.arxiv_2309_07512.no_stateSpace_equiv_driverHistorySpace`,
    `Papers.arxiv_2309_07512.no_stateSpace_equiv_driverPhaseHistorySpace`,
    `Papers.arxiv_2309_07512.nonempty_linearEquiv_driverPhaseHistorySpace_zero`.
  - Synchronization definition (`\label{eq:5}`) & identical synchronization impossibility:
    `Papers.arxiv_2309_07512.IsAsymptoticallySynchronized`,
    `Papers.arxiv_2309_07512.IsIdenticallySynchronizedFrom`,
    `Papers.arxiv_2309_07512.not_isIdenticallySynchronizedFrom_of_driverConstHistory`,
    `Papers.arxiv_2309_07512.not_isIdenticallySynchronizedFrom_of_eventually_ne_zero`.
  - Non-asymptotic-synchronization of non-origin / Region I trajectories and `O(1/C)` gap
    (Sec. 3 & Sec. 6):
    `Papers.arxiv_2309_07512.not_isAsymptoticallySynchronized_of_singleWell_bounded`,
    `Papers.arxiv_2309_07512.not_isAsymptoticallySynchronized_of_tendsto_nonzero`,
    `Papers.arxiv_2309_07512.steadyState_gap_bounds`,
    `Papers.arxiv_2309_07512.exists_synchronization_obstruction_witnesses`.
-/

@[expose] public section

open Filter Metric ODE Real Set
open scoped Topology

namespace Papers.arxiv_2309_07512

/-! ### 1. Retarded History State Spaces vs Finite-Dimensional Response Space -/

section StateSpaceDimension

/-- Continuous scalar history space `C([-τ, 0], ℝ)` carrying the driver position segment. -/
abbrev DriverHistorySpace (τ : ℝ) : Type := C(Set.Icc (-τ) 0, ℝ)

/-- Continuous phase-space history `C([-τ, 0], EuclideanSpace ℝ (Fin 2))` of the delayed Duffing
driver oscillator. -/
abbrev DriverPhaseHistorySpace (τ : ℝ) : Type := C(Set.Icc (-τ) 0, EuclideanSpace ℝ (Fin 2))

/-- For any positive delay `τ > 0`, the driver scalar history space `DriverHistorySpace τ` is
infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_driverHistorySpace {τ : ℝ} (hτ : 0 < τ) :
    ¬ FiniteDimensional ℝ (DriverHistorySpace τ) :=
  not_finiteDimensional_continuousMap_Icc (neg_lt_zero.mpr hτ)

private lemma false_of_finiteDimensional_driverPhaseHistorySpace {τ : ℝ}
    [FiniteDimensional ℝ (DriverPhaseHistorySpace τ)] (hτ : 0 < τ) : False := by
  let e2 : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  let ι : DriverHistorySpace τ →ₗ[ℝ] DriverPhaseHistorySpace τ :=
    { toFun := fun f ↦
        ⟨fun t ↦ e2.symm (fun i : Fin 2 ↦ if i = 0 then f t else 0),
          e2.symm.continuous.comp (continuous_pi fun i ↦ by
            fin_cases i
            · simpa using f.continuous
            · exact continuous_const)⟩
      map_add' := fun f g ↦ ContinuousMap.ext fun t ↦ by
        apply e2.injective
        ext i
        fin_cases i <;> simp [e2]
      map_smul' := fun c f ↦ ContinuousMap.ext fun t ↦ by
        apply e2.injective
        ext i
        fin_cases i <;> simp [e2] }
  have hinj : Function.Injective ι := fun f g hfg ↦ by
    ext t
    have h0 := congr_arg (fun h : DriverPhaseHistorySpace τ ↦ (e2 (h t)) 0) hfg
    simpa [ι, e2] using h0
  have : FiniteDimensional ℝ (DriverHistorySpace τ) := FiniteDimensional.of_injective ι hinj
  exact not_finiteDimensional_driverHistorySpace hτ this

/-- For any positive delay `τ > 0`, the driver phase-space history `DriverPhaseHistorySpace τ` is
infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_driverPhaseHistorySpace {τ : ℝ} (hτ : 0 < τ) :
    ¬ FiniteDimensional ℝ (DriverPhaseHistorySpace τ) :=
  fun hfin ↦ @false_of_finiteDimensional_driverPhaseHistorySpace τ hfin hτ

/-- For any positive delay `τ > 0` and any finite dimension `d` (in particular `d = 2` for the
Duffing response oscillator), there is neither an `ℝ`-linear equivalence nor a continuous
linear equivalence between `DriverHistorySpace τ` and `EuclideanSpace ℝ (Fin d)`. -/
theorem no_stateSpace_equiv_driverHistorySpace {τ : ℝ} (hτ : 0 < τ) (d : ℕ) :
    IsEmpty (DriverHistorySpace τ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ∧
      ¬ Nonempty (DriverHistorySpace τ ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  ⟨isEmpty_linearEquiv_continuousMap_Icc (neg_lt_zero.mpr hτ) (EuclideanSpace ℝ (Fin d)),
    not_nonempty_continuousLinearEquiv_continuousMap_Icc (neg_lt_zero.mpr hτ)
      (EuclideanSpace ℝ (Fin d))⟩

/-- For any positive delay `τ > 0` and any finite dimension `d`, there is neither an `ℝ`-linear
equivalence nor a continuous linear equivalence between `DriverPhaseHistorySpace τ` and
`EuclideanSpace ℝ (Fin d)`. -/
theorem no_stateSpace_equiv_driverPhaseHistorySpace {τ : ℝ} (hτ : 0 < τ) (d : ℕ) :
    IsEmpty (DriverPhaseHistorySpace τ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ∧
      ¬ Nonempty (DriverPhaseHistorySpace τ ≃L[ℝ] EuclideanSpace ℝ (Fin d)) := by
  have hempty : IsEmpty (DriverPhaseHistorySpace τ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    ⟨fun e ↦
      not_finiteDimensional_driverPhaseHistorySpace hτ (LinearEquiv.finiteDimensional e.symm)⟩
  refine ⟨hempty, ?_⟩
  rintro ⟨e⟩
  exact hempty.false e.toLinearEquiv

/-- Sharpness at zero delay: when `τ = 0`, both `DriverHistorySpace 0` and
`DriverPhaseHistorySpace 0` collapse to finite-dimensional vector spaces, with
`DriverPhaseHistorySpace 0 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
theorem nonempty_linearEquiv_driverPhaseHistorySpace_zero :
    FiniteDimensional ℝ (DriverHistorySpace 0) ∧
      FiniteDimensional ℝ (DriverPhaseHistorySpace 0) ∧
      Nonempty (DriverPhaseHistorySpace 0 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  let e1 : DriverHistorySpace 0 ≃ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f ⟨0, by simp, le_rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ContinuousMap.const _ c
      left_inv := fun f ↦ ContinuousMap.ext fun ⟨t, ht⟩ ↦ by
        obtain rfl : t = 0 := le_antisymm ht.2 (by simpa using ht.1); rfl
      right_inv := fun _ ↦ rfl }
  let e2 : DriverPhaseHistorySpace 0 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun f ↦ f ⟨0, by simp, le_rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ContinuousMap.const _ c
      left_inv := fun f ↦ ContinuousMap.ext fun ⟨t, ht⟩ ↦ by
        obtain rfl : t = 0 := le_antisymm ht.2 (by simpa using ht.1); rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨LinearEquiv.finiteDimensional e1.symm, LinearEquiv.finiteDimensional e2.symm, ⟨e2⟩⟩

end StateSpaceDimension

/-! ### 2. Synchronization Criteria and Identical Synchronization Obstructions -/

section SynchronizationCriteria

/-- **Asymptotic synchronization** (`eq:5`): the response position `y t 0` converges to the driver
position `u t 0` as `t → ∞`, i.e., `|u t 0 - y t 0| → 0`. -/
def IsAsymptoticallySynchronized (u y : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Tendsto (fun t ↦ |u t 0 - y t 0|) atTop (𝓝 0)

theorem isAsymptoticallySynchronized_def (u y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsAsymptoticallySynchronized u y = Tendsto (fun t ↦ |u t 0 - y t 0|) atTop (𝓝 0) := rfl

@[grind =]
theorem isAsymptoticallySynchronized_iff {u y : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsAsymptoticallySynchronized u y ↔ Tendsto (fun t ↦ |u t 0 - y t 0|) atTop (𝓝 0) := Iff.rfl

/-- Asymptotic synchronization is equivalent to `y t 0 - u t 0 → 0` as `t → ∞`. -/
theorem isAsymptoticallySynchronized_iff_tendsto_sub_zero
    (u y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsAsymptoticallySynchronized u y ↔ Tendsto (fun t ↦ y t 0 - u t 0) atTop (𝓝 0) := by
  have h : (fun t ↦ |u t 0 - y t 0|) = (fun t ↦ ‖y t 0 - u t 0‖) := funext fun t ↦ by
    rw [Real.norm_eq_abs, abs_sub_comm]
  rw [isAsymptoticallySynchronized_def, h, ← tendsto_zero_iff_norm_tendsto_zero]

/-- **Identical synchronization from time `t₀`**: exact position agreement `y t 0 = u t 0` for all
times `t ≥ t₀`. -/
def IsIdenticallySynchronizedFrom (u y : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) : Prop :=
  ∀ t ≥ t₀, y t 0 = u t 0

theorem isIdenticallySynchronizedFrom_def (u y : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) :
    IsIdenticallySynchronizedFrom u y t₀ = ∀ t ≥ t₀, y t 0 = u t 0 := rfl

@[grind =]
theorem isIdenticallySynchronizedFrom_iff {u y : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} :
    IsIdenticallySynchronizedFrom u y t₀ ↔ ∀ t ≥ t₀, y t 0 = u t 0 := Iff.rfl

/-- Identical synchronization from any finite time `t₀` implies asymptotic synchronization. -/
theorem IsIdenticallySynchronizedFrom.isAsymptoticallySynchronized
    {u y : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (h : IsIdenticallySynchronizedFrom u y t₀) :
    IsAsymptoticallySynchronized u y := by
  rw [isAsymptoticallySynchronized_iff_tendsto_sub_zero]
  have hev : ∀ᶠ t in atTop, y t 0 - u t 0 = 0 :=
    eventually_atTop.mpr ⟨t₀, fun t ht ↦ sub_eq_zero.mpr (h t ht)⟩
  exact tendsto_const_nhds.congr' (hev.mono fun _ ht ↦ ht.symm)

/-- **Necessary condition for identical synchronization**: if `γ ≠ 0` and the response position
agrees identically with the driver position on `[t₀, ∞)`, then substituting `y(t) = u(t)` into
the coupled equations forces the delayed term `u (t - τ) 0 = 0` for all `t > max t₀ 0`,
independently of `μ, α, C`. -/
theorem eq_zero_delay_of_isIdenticallySynchronizedFrom
    {μ α γ τ C t₀ : ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {u y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : γ ≠ 0)
    (hu : IsDriverDuffingSol μ α γ τ φ u)
    (hy : IsCoupledResponseSol μ α C (fun t ↦ u t 0) y₀ y)
    (hsync : IsIdenticallySynchronizedFrom u y t₀)
    {t : ℝ} (ht : max t₀ 0 < t) :
    u (t - τ) 0 = 0 := by
  have ht_pos : 0 < t := (le_max_right t₀ 0).trans_lt ht
  obtain ⟨_, _, hu2⟩ := hu.hasDerivAt_pos_vel ht_pos
  obtain ⟨_, _, hy2⟩ := hy.hasDerivAt_pos_vel ht_pos
  have hderiv_eq : ∀ s ∈ Ioi (max t₀ 0),
      deriv (fun r ↦ y r 0) s = deriv (fun r ↦ u r 0) s := fun s hs ↦
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun r hr ↦
      hsync r ((le_max_left t₀ 0).trans hr.le)).deriv_eq
  have hd2_eq : deriv (deriv (fun s ↦ y s 0)) t = deriv (deriv (fun s ↦ u s 0)) t :=
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) hderiv_eq).deriv_eq
  have hy_eq : y t 0 = u t 0 := hsync t ((le_max_left t₀ 0).trans ht.le)
  have hy'_eq : deriv (fun s ↦ y s 0) t = deriv (fun s ↦ u s 0) t := hderiv_eq t ht
  have hdd_y := hy2.deriv
  have hdd_u := hu2.deriv
  rw [hd2_eq, hdd_u, hy_eq, hy'_eq] at hdd_y
  have hmul : γ * u (t - τ) 0 = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hγ

/-- **Impossibility of identical synchronization from `t₀ = 0` under nonzero constant driver
history** (including `paperDriverConstHistory` where `u₀ = 1`): for all `γ ≠ 0`,
`τ ≥ 0`, and all `μ, α, C : ℝ`, no coupled response trajectory satisfies `y t 0 = u t 0` for all
`t ≥ 0`. -/
theorem not_isIdenticallySynchronizedFrom_of_driverConstHistory
    {μ α γ τ C u₀ v₀ : ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {u y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : γ ≠ 0) (hτ : 0 ≤ τ) (hu₀ : u₀ ≠ 0)
    (hu : IsDriverDuffingSol μ α γ τ (driverConstHistory u₀ v₀) u)
    (hy : IsCoupledResponseSol μ α C (fun t ↦ u t 0) y₀ y) :
    ¬ IsIdenticallySynchronizedFrom u y 0 := by
  intro hsync
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · have hpos_zero : ∀ t > (0 : ℝ), u t 0 = 0 := fun t ht ↦ by
      have h := eq_zero_delay_of_isIdenticallySynchronizedFrom hγ hu hy hsync (by simpa using ht)
      simpa using h
    have hu_cont_on : ContinuousOn (fun t ↦ u t 0) (Ici (-0 : ℝ)) :=
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp_continuousOn
          (isDriverDuffingSol_iff.mp hu).2.1
    have hu_cont : ContinuousWithinAt (fun t ↦ u t 0) (Ici (-0 : ℝ)) 0 :=
      hu_cont_on 0 (by simp)
    have hsub : Ioi (0 : ℝ) ⊆ Ici (-0 : ℝ) := fun _ hx ↦ by
      simp only [neg_zero, mem_Ici]
      exact hx.le
    have htend : Tendsto (fun t ↦ u t 0) (𝓝[>] 0) (𝓝 (u 0 0)) :=
      hu_cont.tendsto.mono_left (nhdsWithin_mono 0 hsub)
    have htend0 : Tendsto (fun t ↦ u t 0) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr'
        ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).mono fun _ ht ↦
          (hpos_zero _ ht).symm)
    have h00 : u 0 0 = 0 := tendsto_nhds_unique htend htend0
    have hhist : u 0 0 = u₀ := by
      have heq := (isDriverDuffingSol_iff.mp hu).1 ⟨by simp, le_rfl⟩
      rw [driverConstHistory_apply] at heq
      simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    exact hu₀ (hhist.symm.trans h00)
  · have ht_gt : max (0 : ℝ) 0 < τ / 2 := by simpa using half_pos hτ_pos
    have h0 := eq_zero_delay_of_isIdenticallySynchronizedFrom hγ hu hy hsync ht_gt
    have hmem : τ / 2 - τ ∈ Icc (-τ) 0 := ⟨by linarith, by linarith⟩
    have heq := (isDriverDuffingSol_iff.mp hu).1 hmem
    rw [driverConstHistory_apply] at heq
    have hu_val : u (τ / 2 - τ) 0 = u₀ := by
      simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    exact hu₀ (hu_val.symm.trans h0)

/-- **Impossibility of identical synchronization from any `t₀` once the driver position stays
nonzero**: whenever `γ ≠ 0` and `∀ᶠ t in atTop, u t 0 ≠ 0`, no coupled response trajectory can
identically synchronize with the driver from any finite time `t₀`. -/
theorem not_isIdenticallySynchronizedFrom_of_eventually_ne_zero
    {μ α γ τ C t₀ : ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {u y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : γ ≠ 0)
    (hu : IsDriverDuffingSol μ α γ τ φ u)
    (hy : IsCoupledResponseSol μ α C (fun t ↦ u t 0) y₀ y)
    (hne : ∀ᶠ t in atTop, u t 0 ≠ 0) :
    ¬ IsIdenticallySynchronizedFrom u y t₀ := by
  intro hsync
  obtain ⟨T, hT⟩ := eventually_atTop.mp hne
  let t : ℝ := max (max t₀ 0) (T + |τ|) + 1
  have ht_max : max t₀ 0 < t := by
    have hle : max t₀ 0 ≤ max (max t₀ 0) (T + |τ|) := le_max_left _ _
    dsimp [t]
    linarith
  have hzero := eq_zero_delay_of_isIdenticallySynchronizedFrom hγ hu hy hsync ht_max
  have hge : T ≤ t - τ := by
    have hle : T + |τ| ≤ max (max t₀ 0) (T + |τ|) := le_max_right _ _
    have hτ_le : τ ≤ |τ| := le_abs_self τ
    dsimp [t]
    linarith
  exact hT (t - τ) hge hzero

end SynchronizationCriteria

/-! ### 3. Impossibility of Asymptotic Synchronization for Non-Origin Trajectories -/

section AsymptoticObstruction

/-- **Analytical non-synchronization theorem (`eq:5`)**: whenever `γ ≠ 0`, `0 ≤ τ`, and a driver
solution `u` remains eventually bounded and eventually bounded away from the saddle origin `0`
(`∃ δ > 0`, `u(t) ≥ δ` eventually or `u(t) ≤ -δ` eventually — covering Region I equilibria
`±√(3/2)` and all single-well oscillations), NO coupled response trajectory `y` can asymptotically
synchronize with `u` (`¬ Tendsto (fun t ↦ |u t 0 - y t 0|) atTop (𝓝 0)`), for any `μ, α, C : ℝ`. -/
theorem not_isAsymptoticallySynchronized_of_singleWell_bounded
    {μ α γ τ C : ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {u y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : γ ≠ 0) (hτ : 0 ≤ τ)
    (hu : IsDriverDuffingSol μ α γ τ φ u)
    (hy : IsCoupledResponseSol μ α C (fun t ↦ u t 0) y₀ y)
    (hbdd : ∃ B : ℝ, ∀ᶠ t in atTop, |u t 0| ≤ B)
    (hsame : ∃ δ : ℝ, 0 < δ ∧
      ((∀ᶠ t in atTop, δ ≤ u t 0) ∨ (∀ᶠ t in atTop, u t 0 ≤ -δ))) :
    ¬ IsAsymptoticallySynchronized u y := by
  intro hsync
  rw [isAsymptoticallySynchronized_iff_tendsto_sub_zero] at hsync
  obtain ⟨B, hB_ev⟩ := hbdd
  obtain ⟨T_B, hT_B⟩ := eventually_atTop.mp hB_ev
  let B0 : ℝ := max B 0
  have hB0_nn : 0 ≤ B0 := le_max_right B 0
  obtain ⟨δ, hδ_pos, hδ_side⟩ := hsame
  have hT_δ_ex : ∃ T_δ : ℝ, (∀ t ≥ T_δ, δ ≤ u t 0) ∨ (∀ t ≥ T_δ, u t 0 ≤ -δ) := by
    rcases hδ_side with hpos | hneg
    · obtain ⟨T_δ, hT_δ⟩ := eventually_atTop.mp hpos
      exact ⟨T_δ, Or.inl hT_δ⟩
    · obtain ⟨T_δ, hT_δ⟩ := eventually_atTop.mp hneg
      exact ⟨T_δ, Or.inr hT_δ⟩
  obtain ⟨T_δ, hT_δ⟩ := hT_δ_ex
  let M : ℝ := |α| * (1 + 3 * (B0 + 1) ^ 2) + |C|
  have hM_nn : 0 ≤ M := by positivity
  let denom : ℝ := 4 + 2 * |μ| + M + 1
  have hdenom_pos : 0 < denom := by positivity
  have hγδ_pos : 0 < |γ| * δ := mul_pos (abs_pos.mpr hγ) hδ_pos
  let ε : ℝ := min 1 ((|γ| * δ / 4) / denom)
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (by positivity) hdenom_pos)
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_frac : ε ≤ (|γ| * δ / 4) / denom := min_le_right _ _
  obtain ⟨T_ε, hT_ε⟩ := Metric.tendsto_atTop.mp hsync ε hε_pos
  let T : ℝ := max (max 1 (τ + 1)) (max T_B (max (T_δ + τ) T_ε))
  have hT_ge1 : 1 ≤ T := (le_max_left 1 (τ + 1)).trans (le_max_left _ _)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  have hT_τ : τ + 1 ≤ T := (le_max_right 1 (τ + 1)).trans (le_max_left _ _)
  have hT_B' : T_B ≤ T := (le_max_left T_B _).trans (le_max_right _ _)
  have hT_δ' : T_δ + τ ≤ T := ((le_max_left _ T_ε).trans (le_max_right T_B _)).trans
    (le_max_right _ _)
  have hT_ε' : T_ε ≤ T := ((le_max_right _ T_ε).trans (le_max_right T_B _)).trans
    (le_max_right _ _)
  let d : ℝ → ℝ := fun t ↦ y t 0 - u t 0
  let dp : ℝ → ℝ := fun t ↦ deriv (fun s ↦ y s 0) t - deriv (fun s ↦ u s 0) t
  let g : ℝ → ℝ := fun t ↦ dp t + μ * d t
  let g' : ℝ → ℝ := fun t ↦
    γ * u (t - τ) 0 - α * (y t 0 * (1 - y t 0 ^ 2) - u t 0 * (1 - u t 0 ^ 2)) - C * d t
  have hd_deriv : ∀ t > (0 : ℝ), HasDerivAt d (dp t) t := fun t ht ↦ by
    obtain ⟨hy0, _, _⟩ := hy.hasDerivAt_pos_vel ht
    obtain ⟨hu0, _, _⟩ := hu.hasDerivAt_pos_vel ht
    have hd_raw : HasDerivAt d (y t 1 - u t 1) t := hy0.sub hu0
    rwa [← hy0.deriv, ← hu0.deriv] at hd_raw
  have hg_deriv : ∀ t > (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦ by
    obtain ⟨_, _, hy2⟩ := hy.hasDerivAt_pos_vel ht
    obtain ⟨_, _, hu2⟩ := hu.hasDerivAt_pos_vel ht
    refine ((hy2.sub hu2).add ((hd_deriv t ht).const_mul μ)).congr_deriv ?_
    dsimp [g', dp, d]
    ring
  have hd_cont1 : ContinuousOn d (Icc T (T + 1)) := fun t ht ↦
    (hd_deriv t (lt_of_lt_of_le hT_pos ht.1)).continuousAt.continuousWithinAt
  have hd_cont2 : ContinuousOn d (Icc (T + 2) (T + 3)) := fun t ht ↦
    (hd_deriv t (by linarith [hT_pos, ht.1])).continuousAt.continuousWithinAt
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_slope⟩ := exists_hasDerivAt_eq_slope d dp (by linarith : T < T + 1)
    hd_cont1 fun t ht ↦ hd_deriv t (by linarith [hT_pos, ht.1])
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_slope⟩ := exists_hasDerivAt_eq_slope d dp
    (by linarith : T + 2 < T + 3) hd_cont2 fun t ht ↦ hd_deriv t (by linarith [hT_pos, ht.1])
  have hξ₁_lt_ξ₂ : ξ₁ < ξ₂ := by linarith [hξ₁_mem.2, hξ₂_mem.1]
  have hξ_gap : 1 < ξ₂ - ξ₁ := by linarith [hξ₁_mem.2, hξ₂_mem.1]
  have hdp₁ : dp ξ₁ = d (T + 1) - d T := by
    have h := hξ₁_slope
    rw [show T + 1 - T = (1 : ℝ) by ring, div_one] at h
    exact h
  have hdp₂ : dp ξ₂ = d (T + 3) - d (T + 2) := by
    have h := hξ₂_slope
    rw [show T + 3 - (T + 2) = (1 : ℝ) by ring, div_one] at h
    exact h
  have hd_bd : ∀ t ≥ T, |d t| ≤ ε := fun t ht ↦ by
    have hdist := hT_ε t (hT_ε'.trans ht)
    rw [Real.dist_eq, sub_zero] at hdist
    exact hdist.le
  have hg_diff_bd : |g ξ₂ - g ξ₁| ≤ (4 + 2 * |μ|) * ε := by
    have hT0 : |d T| ≤ ε := hd_bd T le_rfl
    have hT1 : |d (T + 1)| ≤ ε := hd_bd (T + 1) (by linarith)
    have hT2 : |d (T + 2)| ≤ ε := hd_bd (T + 2) (by linarith)
    have hT3 : |d (T + 3)| ≤ ε := hd_bd (T + 3) (by linarith)
    have hξ₁_le : T ≤ ξ₁ := hξ₁_mem.1.le
    have hξ₂_le : T ≤ ξ₂ := by linarith [hξ₂_mem.1]
    have hξ₁_bd : |d ξ₁| ≤ ε := hd_bd ξ₁ hξ₁_le
    have hξ₂_bd : |d ξ₂| ≤ ε := hd_bd ξ₂ hξ₂_le
    have hid : g ξ₂ - g ξ₁ =
        d (T + 3) - d (T + 2) - (d (T + 1) - d T) + μ * (d ξ₂ - d ξ₁) := by
      dsimp [g]
      rw [hdp₁, hdp₂]
      ring
    rw [hid]
    calc
      |d (T + 3) - d (T + 2) - (d (T + 1) - d T) + μ * (d ξ₂ - d ξ₁)|
        ≤ |d (T + 3) - d (T + 2) - (d (T + 1) - d T)| + |μ * (d ξ₂ - d ξ₁)| := abs_add_le _ _
      _ ≤ (|d (T + 3) - d (T + 2)| + |d (T + 1) - d T|) + |μ| * |d ξ₂ - d ξ₁| := by
            rw [abs_mul]
            exact add_le_add (abs_sub (d (T + 3) - d (T + 2)) (d (T + 1) - d T)) le_rfl
      _ ≤ ((|d (T + 3)| + |d (T + 2)|) + (|d (T + 1)| + |d T|)) +
            |μ| * (|d ξ₂| + |d ξ₁|) := by
            have h1 := add_le_add (abs_sub (d (T + 3)) (d (T + 2))) (abs_sub (d (T + 1)) (d T))
            have h2 := mul_le_mul_of_nonneg_left (abs_sub (d ξ₂) (d ξ₁)) (abs_nonneg μ)
            linarith
      _ ≤ ((ε + ε) + (ε + ε)) + |μ| * (ε + ε) := by
            have h2 := mul_le_mul_of_nonneg_left (add_le_add hξ₂_bd hξ₁_bd) (abs_nonneg μ)
            linarith
      _ = (4 + 2 * |μ|) * ε := by ring
  have hg_cont : ContinuousOn g (Icc ξ₁ ξ₂) := fun t ht ↦
    (hg_deriv t (by linarith [hT_pos, hξ₁_mem.1, ht.1])).continuousAt.continuousWithinAt
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hu_cont : ContinuousOn (fun s ↦ u s 0) (Ici (-τ)) :=
    p0.continuous.comp_continuousOn (isDriverDuffingSol_iff.mp hu).2.1
  have hy_cont : ContinuousOn (fun s ↦ y s 0) (Ici 0) :=
    p0.continuous.comp_continuousOn (isCoupledResponseSol_iff.mp hy).2.1
  have hu_on : ContinuousOn (fun t ↦ u t 0) (Icc ξ₁ ξ₂) :=
    hu_cont.mono fun t ht ↦ by
      simp only [mem_Ici]
      linarith [hT_pos, hξ₁_mem.1, ht.1, hτ]
  have hy_on : ContinuousOn (fun t ↦ y t 0) (Icc ξ₁ ξ₂) :=
    hy_cont.mono fun t ht ↦ by
      simp only [mem_Ici]
      linarith [hT_pos, hξ₁_mem.1, ht.1]
  have hu_del_on : ContinuousOn (fun t ↦ u (t - τ) 0) (Icc ξ₁ ξ₂) :=
    hu_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ by
        simp only [mem_Ici]
        linarith [hT_τ, hξ₁_mem.1, ht.1, hτ]
  have hd_on : ContinuousOn d (Icc ξ₁ ξ₂) := hy_on.sub hu_on
  have hg'_cont : ContinuousOn g' (Icc ξ₁ ξ₂) := by
    dsimp [g']
    refine (((continuousOn_const.mul hu_del_on).sub
      (continuousOn_const.mul ((hy_on.mul (continuousOn_const.sub (hy_on.pow 2))).sub
        (hu_on.mul (continuousOn_const.sub (hu_on.pow 2)))))).sub
      (continuousOn_const.mul hd_on))
  have hftc : ∫ t in ξ₁..ξ₂, g' t = g ξ₂ - g ξ₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ₁_lt_ξ₂.le hg_cont
      (fun t ht ↦ hg_deriv t (by linarith [hT_pos, hξ₁_mem.1, ht.1]))
      (hg'_cont.intervalIntegrable_of_Icc hξ₁_lt_ξ₂.le)
  have herr_bd : ∀ t ∈ Icc ξ₁ ξ₂,
      |-α * (y t 0 * (1 - y t 0 ^ 2) - u t 0 * (1 - u t 0 ^ 2)) - C * d t| ≤ M * ε := fun t ht ↦ by
    have ht_ge : T ≤ t := by linarith [hξ₁_mem.1, ht.1]
    have hdt : |d t| ≤ ε := hd_bd t ht_ge
    have hut : |u t 0| ≤ B0 := (hT_B t (hT_B'.trans ht_ge)).trans (le_max_left B 0)
    have hyt : |y t 0| ≤ B0 + 1 := by
      have hid : y t 0 = u t 0 + d t := by dsimp [d]; ring
      rw [hid]
      exact (abs_add_le (u t 0) (d t)).trans (add_le_add hut (hdt.trans hε_le_one))
    have hfac : y t 0 * (1 - y t 0 ^ 2) - u t 0 * (1 - u t 0 ^ 2) =
        d t * (1 - (y t 0 ^ 2 + y t 0 * u t 0 + u t 0 ^ 2)) := by
      dsimp [d]; ring
    have hpoly : |1 - (y t 0 ^ 2 + y t 0 * u t 0 + u t 0 ^ 2)| ≤ 1 + 3 * (B0 + 1) ^ 2 := by
      have hu1 : |u t 0| ≤ B0 + 1 := hut.trans (by linarith)
      have hy2 : |y t 0| ^ 2 ≤ (B0 + 1) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (y t 0)]) hyt
      have hyu : |y t 0| * |u t 0| ≤ (B0 + 1) ^ 2 := by
        rw [sq]
        exact mul_le_mul hyt hu1 (abs_nonneg _) (by linarith [hB0_nn])
      have hu2 : |u t 0| ^ 2 ≤ (B0 + 1) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (u t 0)]) hu1
      calc
        |1 - (y t 0 ^ 2 + y t 0 * u t 0 + u t 0 ^ 2)|
          ≤ |1| + |y t 0 ^ 2 + y t 0 * u t 0 + u t 0 ^ 2| := abs_sub 1 _
        _ ≤ 1 + (|y t 0 ^ 2| + |y t 0 * u t 0| + |u t 0 ^ 2|) := by
              rw [abs_one]
              have h1 := abs_add_le (y t 0 ^ 2 + y t 0 * u t 0) (u t 0 ^ 2)
              have h2 := abs_add_le (y t 0 ^ 2) (y t 0 * u t 0)
              linarith
        _ = 1 + (|y t 0| ^ 2 + |y t 0| * |u t 0| + |u t 0| ^ 2) := by
              simp only [abs_pow, abs_mul]
        _ ≤ 1 + 3 * (B0 + 1) ^ 2 := by linarith
    have hcub : |α * (y t 0 * (1 - y t 0 ^ 2) - u t 0 * (1 - u t 0 ^ 2))| ≤
        |α| * (1 + 3 * (B0 + 1) ^ 2) * ε := by
      rw [hfac, abs_mul, abs_mul]
      have hprod : |d t| * |1 - (y t 0 ^ 2 + y t 0 * u t 0 + u t 0 ^ 2)| ≤
          ε * (1 + 3 * (B0 + 1) ^ 2) :=
        mul_le_mul hdt hpoly (abs_nonneg _) hε_pos.le
      have hα_mul := mul_le_mul_of_nonneg_left hprod (abs_nonneg α)
      linarith
    calc
      |-α * (y t 0 * (1 - y t 0 ^ 2) - u t 0 * (1 - u t 0 ^ 2)) - C * d t|
        ≤ |-α * (y t 0 * (1 - y t 0 ^ 2) - u t 0 * (1 - u t 0 ^ 2))| + |C * d t| := abs_sub _ _
      _ = |α * (y t 0 * (1 - y t 0 ^ 2) - u t 0 * (1 - u t 0 ^ 2))| + |C| * |d t| := by
            rw [neg_mul, abs_neg, abs_mul C (d t)]
      _ ≤ |α| * (1 + 3 * (B0 + 1) ^ 2) * ε + |C| * ε :=
            add_le_add hcub (mul_le_mul_of_nonneg_left hdt (abs_nonneg C))
      _ = M * ε := by dsimp [M]; ring
  have hMε_lt : M * ε < |γ| * δ / 2 := by
    have h1 : M * ε ≤ M * ((|γ| * δ / 4) / denom) := mul_le_mul_of_nonneg_left hε_frac hM_nn
    have h2 : M / denom < 1 :=
      (div_lt_one hdenom_pos).mpr (by dsimp [denom]; linarith [abs_nonneg μ])
    have h3 : M * ((|γ| * δ / 4) / denom) = (M / denom) * (|γ| * δ / 4) := by ring
    have h4 : (M / denom) * (|γ| * δ / 4) ≤ 1 * (|γ| * δ / 4) :=
      mul_le_mul_of_nonneg_right h2.le (by positivity)
    linarith
  have h4μ_lt : (4 + 2 * |μ|) * ε < |γ| * δ / 2 := by
    have h1 : (4 + 2 * |μ|) * ε ≤ (4 + 2 * |μ|) * ((|γ| * δ / 4) / denom) :=
      mul_le_mul_of_nonneg_left hε_frac (by positivity)
    have h2 : (4 + 2 * |μ|) / denom < 1 := (div_lt_one hdenom_pos).mpr (by dsimp [denom]; linarith)
    have h3 : (4 + 2 * |μ|) * ((|γ| * δ / 4) / denom) = ((4 + 2 * |μ|) / denom) * (|γ| * δ / 4) :=
      by ring
    have h4 : ((4 + 2 * |μ|) / denom) * (|γ| * δ / 4) ≤ 1 * (|γ| * δ / 4) :=
      mul_le_mul_of_nonneg_right h2.le (by positivity)
    linarith
  have hsigned_contra : ∀ s : ℝ, s = 1 ∨ s = -1 →
      (∀ t ∈ Icc ξ₁ ξ₂, |γ| * δ ≤ s * (γ * u (t - τ) 0)) → False := fun s hs hlb ↦ by
    have hs_int : ∀ t ∈ Icc ξ₁ ξ₂, |γ| * δ / 2 ≤ s * g' t := fun t ht ↦ by
      have hid : s * g' t =
          s * (γ * u (t - τ) 0) + s * (-α * (y t 0 * (1 - y t 0 ^ 2) - u t 0 * (1 - u t 0 ^ 2)) -
            C * d t) := by dsimp [g']; ring
      have hs_abs : |s * (-α * (y t 0 * (1 - y t 0 ^ 2) - u t 0 * (1 - u t 0 ^ 2)) - C * d t)| ≤
          M * ε := by
        rw [abs_mul]
        have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
        rw [hs1, one_mul]
        exact herr_bd t ht
      have hterm := (abs_le.mp hs_abs).1
      have hpt := hlb t ht
      linarith
    have hint_mono : ∫ _ in ξ₁..ξ₂, |γ| * δ / 2 ≤ ∫ t in ξ₁..ξ₂, s * g' t :=
      intervalIntegral.integral_mono_on hξ₁_lt_ξ₂.le
        (continuousOn_const.intervalIntegrable_of_Icc hξ₁_lt_ξ₂.le)
        ((continuousOn_const.mul hg'_cont).intervalIntegrable_of_Icc hξ₁_lt_ξ₂.le)
        hs_int
    have hleft : ∫ _ in ξ₁..ξ₂, |γ| * δ / 2 = (ξ₂ - ξ₁) * (|γ| * δ / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hright : ∫ t in ξ₁..ξ₂, s * g' t = s * (g ξ₂ - g ξ₁) := by
      rw [intervalIntegral.integral_const_mul, hftc]
    have hrhs_bd : s * (g ξ₂ - g ξ₁) ≤ (4 + 2 * |μ|) * ε := by
      rcases hs with rfl | rfl
      · simpa using (abs_le.mp hg_diff_bd).2
      · linarith [(abs_le.mp hg_diff_bd).1]
    have hlhs_gt : |γ| * δ / 2 < (ξ₂ - ξ₁) * (|γ| * δ / 2) := by
      have hpos : 0 < |γ| * δ / 2 := by positivity
      have := mul_lt_mul_of_pos_right hξ_gap hpos
      linarith
    linarith
  rcases hT_δ with hpos_u | hneg_u
  · rcases lt_or_gt_of_ne hγ with hγ_neg | hγ_pos
    · refine hsigned_contra (-1) (Or.inr rfl) fun t ht ↦ ?_
      have h1 : δ ≤ u (t - τ) 0 := hpos_u (t - τ) (by linarith [hT_δ', hξ₁_mem.1, ht.1])
      rw [abs_of_neg hγ_neg]
      have hmul := mul_le_mul_of_nonneg_left h1 (neg_pos.mpr hγ_neg).le
      linarith
    · refine hsigned_contra 1 (Or.inl rfl) fun t ht ↦ ?_
      have h1 : δ ≤ u (t - τ) 0 := hpos_u (t - τ) (by linarith [hT_δ', hξ₁_mem.1, ht.1])
      rw [abs_of_pos hγ_pos]
      have hmul := mul_le_mul_of_nonneg_left h1 hγ_pos.le
      linarith
  · rcases lt_or_gt_of_ne hγ with hγ_neg | hγ_pos
    · refine hsigned_contra 1 (Or.inl rfl) fun t ht ↦ ?_
      have h1 : δ ≤ -u (t - τ) 0 := by
        have hle := hneg_u (t - τ) (by linarith [hT_δ', hξ₁_mem.1, ht.1])
        linarith
      rw [abs_of_neg hγ_neg]
      calc
        (-γ) * δ ≤ (-γ) * (-u (t - τ) 0) :=
          mul_le_mul_of_nonneg_left h1 (neg_pos.mpr hγ_neg).le
        _ = 1 * (γ * u (t - τ) 0) := by ring
    · refine hsigned_contra (-1) (Or.inr rfl) fun t ht ↦ ?_
      have h1 : δ ≤ -u (t - τ) 0 := by
        have hle := hneg_u (t - τ) (by linarith [hT_δ', hξ₁_mem.1, ht.1])
        linarith
      rw [abs_of_pos hγ_pos]
      calc
        γ * δ ≤ γ * (-u (t - τ) 0) := mul_le_mul_of_nonneg_left h1 hγ_pos.le
        _ = (-1) * (γ * u (t - τ) 0) := by ring

/-- **Analytical non-synchronization for convergent non-origin driver trajectories**: if `γ ≠ 0`,
`0 ≤ τ`, and the driver position `u t 0` converges to a nonzero limit `x_* ≠ 0` (covering all
Region I trajectories converging to `±√(3/2)`), then for every coupling `C : ℝ`, NO coupled
response trajectory `y` achieves `|u t 0 - y t 0| → 0`. -/
theorem not_isAsymptoticallySynchronized_of_tendsto_nonzero
    {μ α γ τ C xstar : ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {u y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : γ ≠ 0) (hτ : 0 ≤ τ) (hx : xstar ≠ 0)
    (hu : IsDriverDuffingSol μ α γ τ φ u)
    (hy : IsCoupledResponseSol μ α C (fun t ↦ u t 0) y₀ y)
    (htend : Tendsto (fun t ↦ u t 0) atTop (𝓝 xstar)) :
    ¬ IsAsymptoticallySynchronized u y := by
  have hbdd : ∃ B : ℝ, ∀ᶠ t in atTop, |u t 0| ≤ B := by
    refine ⟨|xstar| + 1, ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp htend 1 zero_lt_one] with t ht
    rw [Real.dist_eq] at ht
    linarith [abs_sub_abs_le_abs_sub (u t 0) xstar]
  have hsame : ∃ δ : ℝ, 0 < δ ∧
      ((∀ᶠ t in atTop, δ ≤ u t 0) ∨ (∀ᶠ t in atTop, u t 0 ≤ -δ)) := by
    refine ⟨|xstar| / 2, half_pos (abs_pos.mpr hx), ?_⟩
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · refine Or.inr ?_
      filter_upwards [Metric.tendsto_nhds.mp htend (|xstar| / 2) (half_pos (abs_pos.mpr hx))]
        with t ht
      rw [Real.dist_eq, abs_of_neg hx_neg] at ht
      have hx_abs := abs_of_neg hx_neg
      linarith [(abs_lt.mp ht).2]
    · refine Or.inl ?_
      filter_upwards [Metric.tendsto_nhds.mp htend (|xstar| / 2) (half_pos (abs_pos.mpr hx))]
        with t ht
      rw [Real.dist_eq, abs_of_pos hx_pos] at ht
      have hx_abs := abs_of_pos hx_pos
      linarith [(abs_lt.mp ht).1]
  exact not_isAsymptoticallySynchronized_of_singleWell_bounded hγ hτ hu hy hbdd hsame

/-- **Constant steady driver fails to synchronize response** at the standing parameters: whenever
`x_* = ±√(3/2)`, `γ ≠ 0`, `0 ≤ τ`, and `C : ℝ`, NO coupled response trajectory driven by
`x₁ ≡ x_*` asymptotically synchronizes with `x_*`. -/
theorem not_isAsymptoticallySynchronized_paper_steady_driver
    {μ τ C s : ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hτ : 0 ≤ τ) (hs : s = 1 ∨ s = -1)
    (hy : IsCoupledResponseSol μ paperAlpha C
      (fun _ ↦ s * driverEqPlus paperAlpha paperGamma) y₀ y) :
    ¬ IsAsymptoticallySynchronized
      (fun _ ↦ WithLp.toLp 2 ![s * driverEqPlus paperAlpha paperGamma, 0]) y := by
  let xstar : ℝ := s * driverEqPlus paperAlpha paperGamma
  have heq : paperGamma * xstar + paperAlpha * xstar * (1 - xstar ^ 2) = 0 := by
    have hsq : driverEqPlus paperAlpha paperGamma ^ 2 = 3 / 2 := by
      rw [abs_driverEqPlus_sub_paperDecimal_lt.1, Real.sq_sqrt (by norm_num)]
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hx2 : xstar ^ 2 = 3 / 2 := by dsimp [xstar]; rw [mul_pow, hs2, one_mul, hsq]
    rw [paperGamma_def, paperAlpha_def]
    linear_combination xstar * hx2
  have hu : IsDriverDuffingSol μ paperAlpha paperGamma τ
      (fun _ ↦ WithLp.toLp 2 ![xstar, 0]) (fun _ ↦ WithLp.toLp 2 ![xstar, 0]) :=
    const_isDriverDuffingSol heq
  have hxne : xstar ≠ 0 := by
    have hdp_pos : 0 < driverEqPlus paperAlpha paperGamma := by
      linarith [abs_driverEqPlus_sub_paperDecimal_lt.2.1]
    rcases hs with rfl | rfl
    · dsimp [xstar]; positivity
    · dsimp [xstar]; linarith
  exact not_isAsymptoticallySynchronized_of_tendsto_nonzero
    (by rw [paperGamma_def]; norm_num) hτ hxne hu
    (by simpa [xstar] using hy) tendsto_const_nhds

end AsymptoticObstruction

/-! ### 4. Quantitative Steady-State Separation Bounds and Witnesses -/

section SteadyStateGapsAndWitnesses

/-- **Quantitative `O(1/C)` steady-state separation bound** in the same well: for any coupling
`C > 0` and any same-well equilibrium `y_*` between `s` and `x_* = s √(3/2)` (`s = ±1`) solving
`α y_* (1 - y_*^2) = C (x_* - y_*)`, the asymptotic separation satisfies
`0 < |x_* - y_*| < √(3/2) / (2 * C)`. -/
theorem steadyState_gap_bounds {C s ystar : ℝ}
    (hC : 0 < C) (hs : s = 1 ∨ s = -1)
    (hy_gt : 1 < s * ystar)
    (hy_lt : s * ystar < s * (s * driverEqPlus paperAlpha paperGamma))
    (heq : paperAlpha * ystar * (1 - ystar ^ 2) =
      C * (s * driverEqPlus paperAlpha paperGamma - ystar)) :
    let xstar := s * driverEqPlus paperAlpha paperGamma
    0 < |xstar - ystar| ∧ |xstar - ystar| < Real.sqrt (3 / 2) / (2 * C) := by
  intro xstar
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hdp_eq : driverEqPlus paperAlpha paperGamma = Real.sqrt (3 / 2) :=
    abs_driverEqPlus_sub_paperDecimal_lt.1
  have hsx : s * xstar = Real.sqrt (3 / 2) := by
    dsimp [xstar]
    rw [← mul_assoc, ← sq, hs2, one_mul, hdp_eq]
  have hy_lt' : s * ystar < Real.sqrt (3 / 2) := by rwa [hsx] at hy_lt
  have hy_sq_gt : 1 < ystar ^ 2 := by
    have : 1 ^ 2 < (s * ystar) ^ 2 := by nlinarith
    simpa [mul_pow, hs2] using this
  have hy_sq_lt : ystar ^ 2 < 3 / 2 := by
    have : (s * ystar) ^ 2 < Real.sqrt (3 / 2) ^ 2 := by nlinarith
    rw [mul_pow, hs2, one_mul, Real.sq_sqrt (by norm_num)] at this
    exact this
  have hC_eq : C * (xstar - ystar) = ystar * (ystar ^ 2 - 1) := by
    rw [← heq, paperAlpha_def]
    ring
  have hy_ne : ystar ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hy_gt
    linarith
  have hgap_ne : xstar - ystar ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hC_eq
    rcases mul_eq_zero.mp hC_eq.symm with h1 | h2
    · exact hy_ne h1
    · linarith
  refine ⟨abs_pos.mpr hgap_ne, ?_⟩
  have hprod : C * |xstar - ystar| = |ystar| * |ystar ^ 2 - 1| := by
    rw [← abs_of_pos hC, ← abs_mul, hC_eq, abs_mul]
  have hy_abs : |ystar| < Real.sqrt (3 / 2) := by
    have hsy_pos : 0 < s * ystar := by linarith
    have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [← one_mul |ystar|, ← habs_s, ← abs_mul, abs_of_pos hsy_pos]
    exact hy_lt'
  have hdif_abs : |ystar ^ 2 - 1| < 1 / 2 := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hmul_lt : C * |xstar - ystar| < Real.sqrt (3 / 2) / 2 := by
    rw [hprod]
    calc
      |ystar| * |ystar ^ 2 - 1| < Real.sqrt (3 / 2) * (1 / 2) :=
        mul_lt_mul' hy_abs.le hdif_abs (abs_nonneg _) (Real.sqrt_pos.mpr (by norm_num))
      _ = Real.sqrt (3 / 2) / 2 := by ring
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- **Summary intended-domain synchronization obstruction witness**: for every positive delay
`τ > 0`, the standing constant driver history `paperDriverConstHistory` fails both state-space
equivalence with `EuclideanSpace ℝ (Fin 2)` and identical synchronization from `t₀ = 0`, any
steady driver at `x_* = √(3/2)` fails asymptotic synchronization with the global `C = 0.06` and
`C = 1` coupled response trajectories from `paperResponseInit`, and every `C > 0` admits a shifted
same-well equilibrium with gap `0 < |x_* - y_*| < √(3/2) / (2 * C)`. -/
theorem exists_synchronization_obstruction_witnesses :
    (∀ τ > (0 : ℝ), IsEmpty (DriverPhaseHistorySpace τ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) ∧
    (FiniteDimensional ℝ (DriverPhaseHistorySpace 0) ∧
      Nonempty (DriverPhaseHistorySpace 0 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) ∧
    (∀ C : ℝ, ∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
      IsCoupledResponseSol paperMu paperAlpha C
        (fun _ ↦ driverEqPlus paperAlpha paperGamma) paperResponseInit y →
      ¬ IsAsymptoticallySynchronized
        (fun _ ↦ WithLp.toLp 2 ![driverEqPlus paperAlpha paperGamma, 0]) y) ∧
    (∃ y : ℝ → EuclideanSpace ℝ (Fin 2),
      IsCoupledResponseSol paperMu paperAlpha (6 / 100)
        (fun _ ↦ driverEqPlus paperAlpha paperGamma) paperResponseInit y ∧
      ¬ IsAsymptoticallySynchronized
        (fun _ ↦ WithLp.toLp 2 ![driverEqPlus paperAlpha paperGamma, 0]) y) ∧
    (∀ C > (0 : ℝ), ∃ ystar : ℝ,
      1 < ystar ∧ ystar < driverEqPlus paperAlpha paperGamma ∧
      paperAlpha * ystar * (1 - ystar ^ 2) =
        C * (driverEqPlus paperAlpha paperGamma - ystar) ∧
      0 < |driverEqPlus paperAlpha paperGamma - ystar| ∧
      |driverEqPlus paperAlpha paperGamma - ystar| < Real.sqrt (3 / 2) / (2 * C)) := by
  have hμ : 0 ≤ paperMu := by rw [paperMu_def]; norm_num
  have hα : paperAlpha < 0 := by rw [paperAlpha_def]; norm_num
  have hγ : paperGamma < 0 := by rw [paperGamma_def]; norm_num
  obtain ⟨y006, hy006, _, _⟩ := existsUnique_global_coupled_const_sol hμ hα
    (by norm_num : (0 : ℝ) ≤ 6 / 100) (driverEqPlus paperAlpha paperGamma) paperResponseInit
  have hn006 : ¬ IsAsymptoticallySynchronized
      (fun _ ↦ WithLp.toLp 2 ![driverEqPlus paperAlpha paperGamma, 0]) y006 := by
    have hns := not_isAsymptoticallySynchronized_paper_steady_driver (μ := paperMu) (τ := 1)
      (C := 6 / 100) (s := 1) zero_le_one (Or.inl rfl) (by simpa using hy006)
    simpa using hns
  refine ⟨fun τ hτ ↦ (no_stateSpace_equiv_driverPhaseHistorySpace hτ 2).1,
    ⟨nonempty_linearEquiv_driverPhaseHistorySpace_zero.2.1,
      nonempty_linearEquiv_driverPhaseHistorySpace_zero.2.2⟩,
    fun C y hy ↦ ?_, ⟨y006, hy006, hn006⟩, fun C hC ↦ ?_⟩
  · have hns := not_isAsymptoticallySynchronized_paper_steady_driver (μ := paperMu) (τ := 1)
      (C := C) (s := 1) zero_le_one (Or.inl rfl) (by simpa using hy)
    simpa using hns
  · obtain ⟨ystar, hy_gt, hy_lt, heq, _⟩ := exists_shifted_sameWell_equilibrium
      (μ := paperMu) hα hγ hC (Or.inl rfl)
    have hgap := steadyState_gap_bounds hC (Or.inl rfl) (by simpa using hy_gt)
      (by simpa using hy_lt) (by simpa using heq)
    exact ⟨ystar, by simpa using hy_gt, by simpa using hy_lt, by simpa using heq,
      by simpa using hgap.1, by simpa using hgap.2⟩

end SteadyStateGapsAndWitnesses

end Papers.arxiv_2309_07512

end
