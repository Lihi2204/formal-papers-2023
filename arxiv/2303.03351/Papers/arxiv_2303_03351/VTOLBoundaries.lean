module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktoriya Nikitina, Sergejs Rogovs,
   Matthias Gerdts, "Piecewise linear value function approximations in nonlinear dynamic
   scheduling problems with VTOLs", arXiv:2303.03351, https://arxiv.org/abs/2303.03351. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03351.VTOLProblem

/-!
# Target Boundary, Finite-Time Reachability, and Time-Shift Symmetry (`arXiv:2303.03351`, §3)

Supplemental Section 3 properties for the bilevel VTOL scheduling and shortest-path formulation in
`Papers.arxiv_2303_03351.VTOLProblem`:

1. **Terminal stationarity bound (`VTOLFleet.IsLastArrivalBeforeTStar`)**: formalizes the
   Assumption 3 lower bound `t_i + D_i(t_i) ≤ tStar` for all VTOLs `i : Fin N`.
2. **Target boundary conditions (`vtolValueFun_eq_zero_of_mem_target`,
   `vtolShortestPathLen_eq_zero_of_mem_target`)**: proves `V_h(t₀, x₀) = 0` for `x₀ ∈ Ω_T` on
   `vtolValueFun` (defined in `VTOLProblem.lean`) and `vtolShortestPathLen`.
3. **Assumption 1 finite-time reachability extension (`IsVTOLFiniteTimeReachable`,
   `isVTOLPathAdmissible_of_finiteTimeReachable`)**: extends any finite-horizon admissible
   trajectory hitting `Ω_T` at time `T` by hovering (`u = 0`) to an infinite-horizon
   `IsVTOLPathAdmissible` pair with `vtolPathLength ≤ T - t_i`.
4. **Without-loss-of-generality `t_min = 0` shift symmetry (`VTOLFleet.shiftTime`,
   `shiftTime_vtolShortestPathLen`, `shiftTime_isVTOLScheduleFeasible_iff`,
   `shiftTime_vtolScheduleObj`)**: shows shifting all time arguments by `t₀` leaves path lengths,
   flight durations, and scheduling feasibility invariant while shifting `vtolScheduleObj` by
   `-N * t₀`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_03351`:

- `VTOLFleet.IsLastArrivalBeforeTStar`, `VTOLFleet.isLastArrivalBeforeTStar_def`,
  `VTOLFleet.isLastArrivalBeforeTStar_iff`.
- `vtolValueFun_eq_zero_of_mem_target`, `vtolShortestPathLen_eq_zero_of_mem_target`.
- `IsVTOLFiniteTimeReachable`, `isVTOLFiniteTimeReachable_def`, `isVTOLFiniteTimeReachable_iff`,
  `isVTOLPathAdmissible_of_finiteTimeReachable`.
- `VTOLFleet.shiftTime`, `shiftTime_vtolShortestPathLen`, `shiftTime_vtolFlightDuration`,
  `shiftTime_isVTOLScheduleFeasible_iff`, `shiftTime_vtolScheduleObj`.

## Source correspondence

In `manuscript.tex`:
- `\label{ass:fin_time}`: `IsVTOLFiniteTimeReachable`,
  `isVTOLPathAdmissible_of_finiteTimeReachable`.
- `\label{ass:t*}`: `VTOLFleet.IsLastArrivalBeforeTStar`.
- `\label{prob:OCP}`, `\label{eq:Eikonal}` (`t_min = 0`, `V = 0` on `\partial \Omega_T`):
  `vtolValueFun_eq_zero_of_mem_target`, `vtolShortestPathLen_eq_zero_of_mem_target`,
  `VTOLFleet.shiftTime`, `shiftTime_vtolShortestPathLen`, `shiftTime_isVTOLScheduleFeasible_iff`.

## Formalization Notes

- `\label{eq:Eikonal}` in `manuscript.tex` (`arXiv:2303.03351`)
  omits the `t` argument in `V_h(x_i) = 0` for `x ∈ \partial Ω_T` as well as `-\partial_t V_h`;
  `vtolValueFun_eq_zero_of_mem_target` states the time-dependent boundary condition
  `vtolValueFun fleet t₀ x₀ = 0` across `t₀` and `x₀ ∈ Ω_T`.
-/

@[expose] public section

namespace Papers.arxiv_2303_03351

open Filter MeasureTheory Set Topology

section BoundaryAndAssumptions

/-- Assumption 3 terminal-time bound: every VTOL arrives at `\Omega_T` at or
before `fleet.tStar`. -/
def VTOLFleet.IsLastArrivalBeforeTStar {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (t : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, t i + vtolFlightDuration fleet i (t i) ≤ fleet.tStar

/-- Definitional unfolding of `VTOLFleet.IsLastArrivalBeforeTStar`. -/
theorem VTOLFleet.isLastArrivalBeforeTStar_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (t : Fin N → ℝ) :
    fleet.IsLastArrivalBeforeTStar t =
      (∀ i : Fin N, t i + vtolFlightDuration fleet i (t i) ≤ fleet.tStar) := rfl

/-- Equivalence characterization of `VTOLFleet.IsLastArrivalBeforeTStar`. -/
@[simp, grind =]
lemma VTOLFleet.isLastArrivalBeforeTStar_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (t : Fin N → ℝ) :
    fleet.IsLastArrivalBeforeTStar t ↔
      ∀ i : Fin N, t i + vtolFlightDuration fleet i (t i) ≤ fleet.tStar := Iff.rfl

/-- **Target boundary condition**: when the domain is
partitioned for all `t ≥ t₀` and `x₀ ∈ fleet.target`, `vtolValueFun fleet t₀ x₀ = 0`. -/
theorem vtolValueFun_eq_zero_of_mem_target {n_x N P : ℕ} {fleet : VTOLFleet n_x N P} {t₀ : ℝ}
    (hp : ∀ t ≥ t₀, fleet.IsPartitionedAt t) {x₀ : EuclideanSpace ℝ (Fin n_x)}
    (hx₀ : x₀ ∈ fleet.target) :
    vtolValueFun fleet t₀ x₀ = 0 := by
  rw [vtolValueFun_apply, Dynamics.nonautonomousCtsValueFun_apply]
  have hzero_cost : Dynamics.nonautonomousCtsCost
      (fun t y _ ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) y)
      0 t₀ (fun _ ↦ x₀) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n_x))) = 0 := by
    rw [Dynamics.nonautonomousCtsCost_apply]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hnot : x₀ ∉ fleet.freeSpace (t₀ + s) :=
      (hp (t₀ + s) (by linarith [hs.out])).not_mem_freeSpace_of_mem_target hx₀
    rw [Set.indicator_of_notMem hnot, mul_zero]
  have hadm : ((fun _ : ℝ ↦ x₀) 0 = x₀ ∧ ContinuousOn (fun _ : ℝ ↦ x₀) (Ici 0) ∧
      (∀ᵐ s ∂volume.restrict (Ici 0),
        (0 : EuclideanSpace ℝ (Fin n_x)) ∈ vtolControlSet fleet (t₀ + s) x₀) ∧
      (∀ s : ℝ, 0 ≤ s →
        IntervalIntegrable (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n_x))) volume 0 s ∧
          x₀ = x₀ + ∫ _ in (0 : ℝ)..s, (0 : EuclideanSpace ℝ (Fin n_x))) ∧
      IntegrableOn (fun s ↦ Real.exp (-(0 : ℝ) * s) *
          Set.indicator (fleet.freeSpace (t₀ + s)) (fun _ ↦ (1 : ℝ)) x₀)
        (Ioi 0) volume) := by
    refine ⟨rfl, continuousOn_const, ?_, fun s _ ↦ ⟨intervalIntegrable_const, by simp⟩, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      rw [vtolControlSet_of_mem_target_of_partitioned
        (hp (t₀ + s) (le_add_of_nonneg_right hs)) hx₀]
      exact mem_singleton_iff.mpr rfl
    · refine integrableOn_zero.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
      have hnot : x₀ ∉ fleet.freeSpace (t₀ + s) :=
        (hp (t₀ + s) (by linarith [hs.out])).not_mem_freeSpace_of_mem_target hx₀
      rw [Set.indicator_of_notMem hnot, mul_zero]
  refine le_antisymm ?_ (Real.sInf_nonneg ?_)
  · refine csInf_le ⟨0, ?_⟩ ⟨fun _ ↦ x₀, fun _ ↦ 0, hadm, hzero_cost.symm⟩
    rintro _ ⟨x, u, _, rfl⟩
    rw [Dynamics.nonautonomousCtsCost_apply]
    exact setIntegral_nonneg measurableSet_Ioi fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  · rintro _ ⟨x, u, _, rfl⟩
    rw [Dynamics.nonautonomousCtsCost_apply]
    exact setIntegral_nonneg measurableSet_Ioi fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- Direct target boundary condition for `vtolShortestPathLen` when `fleet.initPos i ∈ target`. -/
theorem vtolShortestPathLen_eq_zero_of_mem_target {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    {i : Fin N} {t_i : ℝ} (hp : ∀ t ≥ t_i, fleet.IsPartitionedAt t)
    (hx₀ : fleet.initPos i ∈ fleet.target) :
    vtolShortestPathLen fleet i t_i = 0 := by
  refine le_antisymm ?_ (vtolShortestPathLen_nonneg fleet i t_i)
  let x : ℝ → EuclideanSpace ℝ (Fin n_x) := fun _ ↦ fleet.initPos i
  let u : ℝ → EuclideanSpace ℝ (Fin n_x) := fun _ ↦ 0
  have hadm : IsVTOLPathAdmissible fleet i t_i x u := by
    refine ⟨rfl, continuousOn_const, fun _ _ ↦ Or.inr hx₀, ?_,
      fun _ _ ↦ ⟨intervalIntegrable_const, by simp [x, u]⟩, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [vtolControlSet_of_mem_target_of_partitioned (hp t ht) hx₀, mem_singleton_iff]
    · refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      rw [Set.indicator_of_notMem ((hp t ht.out.le).not_mem_freeSpace_of_mem_target hx₀)]
  have hlen : vtolPathLength fleet x t_i = 0 := by
    rw [vtolPathLength_apply]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [Set.indicator_of_notMem ((hp t ht.out.le).not_mem_freeSpace_of_mem_target hx₀)]
  exact (vtolShortestPathLen_le hadm).trans_eq hlen

/-- Finite-time hitting predicate: trajectory `(x, u)` starts at
`fleet.initPos i` at time `t_i`, remains admissible on `[t_i, T]`, and hits `fleet.target` at finite
time `T ≥ t_i`. -/
def IsVTOLFiniteTimeReachable {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N)
    (t_i T : ℝ) (x u : ℝ → EuclideanSpace ℝ (Fin n_x)) : Prop :=
  t_i ≤ T ∧
    x t_i = fleet.initPos i ∧
    ContinuousOn x (Icc t_i T) ∧
    (∀ t ∈ Icc t_i T, x t ∈ fleet.freeSpace t ∪ fleet.target) ∧
    (∀ᵐ t ∂volume.restrict (Icc t_i T), u t ∈ vtolControlSet fleet t (x t)) ∧
    (∀ t ∈ Icc t_i T, IntervalIntegrable u volume t_i t ∧
      x t = fleet.initPos i + ∫ s in t_i..t, u s) ∧
    x T ∈ fleet.target

/-- Definitional unfolding of `IsVTOLFiniteTimeReachable`. -/
theorem isVTOLFiniteTimeReachable_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N)
    (t_i T : ℝ) (x u : ℝ → EuclideanSpace ℝ (Fin n_x)) :
    IsVTOLFiniteTimeReachable fleet i t_i T x u =
      (t_i ≤ T ∧ x t_i = fleet.initPos i ∧ ContinuousOn x (Icc t_i T) ∧
        (∀ t ∈ Icc t_i T, x t ∈ fleet.freeSpace t ∪ fleet.target) ∧
        (∀ᵐ t ∂volume.restrict (Icc t_i T), u t ∈ vtolControlSet fleet t (x t)) ∧
        (∀ t ∈ Icc t_i T, IntervalIntegrable u volume t_i t ∧
          x t = fleet.initPos i + ∫ s in t_i..t, u s) ∧
        x T ∈ fleet.target) := rfl

/-- Equivalence characterization of `IsVTOLFiniteTimeReachable`. -/
@[simp, grind =]
lemma isVTOLFiniteTimeReachable_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N)
    (t_i T : ℝ) (x u : ℝ → EuclideanSpace ℝ (Fin n_x)) :
    IsVTOLFiniteTimeReachable fleet i t_i T x u ↔
      t_i ≤ T ∧ x t_i = fleet.initPos i ∧ ContinuousOn x (Icc t_i T) ∧
        (∀ t ∈ Icc t_i T, x t ∈ fleet.freeSpace t ∪ fleet.target) ∧
        (∀ᵐ t ∂volume.restrict (Icc t_i T), u t ∈ vtolControlSet fleet t (x t)) ∧
        (∀ t ∈ Icc t_i T, IntervalIntegrable u volume t_i t ∧
          x t = fleet.initPos i + ∫ s in t_i..t, u s) ∧
        x T ∈ fleet.target := Iff.rfl

/-- **Assumption 1 admissibility extension**: any finite-time hitting pair `(x, u)` on `[t_i, T]`
whose free-space indicator is measurable on `(t_i, T]` extends by hovering (`u = 0`) at `x T` for
`t > T` to an infinite-horizon `IsVTOLPathAdmissible` pair with `vtolPathLength ≤ T - t_i` and
`vtolShortestPathLen ≤ T - t_i`. -/
theorem isVTOLPathAdmissible_of_finiteTimeReachable {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    {i : Fin N} {t_i T : ℝ} {x u : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (hreach : IsVTOLFiniteTimeReachable fleet i t_i T x u)
    (hp : ∀ t ≥ T, fleet.IsPartitionedAt t)
    (hmeas : AEStronglyMeasurable
      (fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x t))
      (volume.restrict (Ioc t_i T))) :
    let xExt : ℝ → EuclideanSpace ℝ (Fin n_x) := fun t ↦ if t ≤ T then x t else x T
    let uExt : ℝ → EuclideanSpace ℝ (Fin n_x) := fun t ↦ if t ≤ T then u t else 0
    IsVTOLPathAdmissible fleet i t_i xExt uExt ∧
      vtolPathLength fleet xExt t_i ≤ T - t_i ∧
      vtolShortestPathLen fleet i t_i ≤ T - t_i := by
  classical
  rcases hreach with ⟨htT, hx0, hxc, hxsafe, huae, hxint, hxT⟩
  let xExt : ℝ → EuclideanSpace ℝ (Fin n_x) := fun t ↦ if t ≤ T then x t else x T
  let uExt : ℝ → EuclideanSpace ℝ (Fin n_x) := fun t ↦ if t ≤ T then u t else 0
  have hIci_eq : Ici t_i = Icc t_i T ∪ Ici T := by
    ext t; simp only [mem_Ici, mem_union, mem_Icc]; constructor
    · intro ht
      rcases le_total t T with hle | hge
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr hge
    · rintro (⟨ht, _⟩ | hge)
      · exact ht
      · exact htT.trans hge
  have hxExt_cont : ContinuousOn xExt (Ici t_i) := by
    rw [hIci_eq]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
    · exact hxc.congr fun t ht ↦ by dsimp only [xExt]; exact ite_eq_left ht.2
    · exact continuousOn_const.congr fun t ht ↦ by
        dsimp only [xExt]
        split_ifs with h
        · exact congrArg x (le_antisymm h ht)
        · rfl
  have hxExt_safe : ∀ t ≥ t_i, xExt t ∈ fleet.freeSpace t ∪ fleet.target := by
    intro t ht
    by_cases hle : t ≤ T
    · simpa [xExt, hle] using hxsafe t ⟨ht, hle⟩
    · simp only [xExt, ite_eq_right hle]
      exact Or.inr hxT
  have huae_ext : ∀ᵐ t ∂volume.restrict (Ici t_i), uExt t ∈ vtolControlSet fleet t (xExt t) := by
    rw [ae_restrict_iff' measurableSet_Ici]
    have hae1 : ∀ᵐ t ∂volume, t ∈ Icc t_i T → u t ∈ vtolControlSet fleet t (x t) :=
      (ae_restrict_iff' measurableSet_Icc).mp huae
    filter_upwards [hae1] with t ht1 hti
    by_cases hle : t ≤ T
    · simp only [uExt, xExt, ite_eq_left hle]
      exact ht1 ⟨hti, hle⟩
    · have hgt : T < t := not_le.mp hle
      simp only [uExt, xExt, ite_eq_right hle]
      rw [vtolControlSet_of_mem_target_of_partitioned (hp t hgt.le) hxT, mem_singleton_iff]
  have hxExt_int : ∀ t ≥ t_i, IntervalIntegrable uExt volume t_i t ∧
      xExt t = fleet.initPos i + ∫ s in t_i..t, uExt s := by
    intro t ht
    by_cases hle : t ≤ T
    · have hEqOn : EqOn uExt u (uIoo t_i t) := fun s hs ↦ by
        rw [uIoo_of_le ht] at hs
        dsimp only [uExt]
        exact ite_eq_left (hs.2.le.trans hle)
      have ⟨hi, hint⟩ := hxint t ⟨ht, hle⟩
      have hiExt : IntervalIntegrable uExt volume t_i t := hi.congr_uIoo hEqOn.symm
      have hae_u : ∀ᵐ s ∂volume.restrict (uIoc t_i t), uExt s = u s := by
        rw [uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
        exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ hEqOn (by rwa [uIoo_of_le ht])
      refine ⟨hiExt, ?_⟩
      dsimp only [xExt]
      rw [ite_eq_left hle, intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae_u)]
      exact hint
    · have hgt : T < t := not_le.mp hle
      have hEqOn1 : EqOn uExt u (uIoo t_i T) := fun s hs ↦ by
        rw [uIoo_of_le htT] at hs
        dsimp only [uExt]
        exact ite_eq_left hs.2.le
      have hEqOn2 : EqOn uExt (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n_x))) (uIoo T t) :=
        fun s hs ↦ by
          rw [uIoo_of_le hgt.le] at hs
          dsimp only [uExt]
          exact ite_eq_right (not_le.mpr hs.1)
      have ⟨hi1, hint1⟩ := hxint T ⟨htT, le_rfl⟩
      have hi1Ext : IntervalIntegrable uExt volume t_i T := hi1.congr_uIoo hEqOn1.symm
      have hi2Ext : IntervalIntegrable uExt volume T t :=
        intervalIntegrable_const.congr_uIoo hEqOn2.symm
      have hae1 : ∀ᵐ s ∂volume.restrict (uIoc t_i T), uExt s = u s := by
        rw [uIoc_of_le htT, ← restrict_Ioo_eq_restrict_Ioc]
        exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          hEqOn1 (by rwa [uIoo_of_le htT])
      have hae2 : ∀ᵐ s ∂volume.restrict (uIoc T t), uExt s = 0 := by
        rw [uIoc_of_le hgt.le, ← restrict_Ioo_eq_restrict_Ioc]
        exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          hEqOn2 (by rwa [uIoo_of_le hgt.le])
      refine ⟨hi1Ext.trans hi2Ext, ?_⟩
      dsimp only [xExt]
      rw [ite_eq_right hle, ← intervalIntegral.integral_add_adjacent_intervals hi1Ext hi2Ext,
        intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae1),
        intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae2),
        intervalIntegral.integral_zero, add_zero]
      exact hint1
  have hCost_Ioc : IntegrableOn
      (fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (xExt t))
      (Ioc t_i T) volume := by
    have hbd : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc t_i T) volume :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hmeasExt : AEStronglyMeasurable
        (fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (xExt t))
        (volume.restrict (Ioc t_i T)) :=
      hmeas.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        simp only [xExt, ite_eq_left ht.2])
    refine Integrable.mono hbd hmeasExt (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _),
      Real.norm_eq_abs, abs_one]
    exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
  have hCost_Ioi : IntegrableOn
      (fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (xExt t))
      (Ioi t_i) volume := by
    have hsub : Ioi t_i = Ioc t_i T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi htT).symm
    rw [hsub]
    refine hCost_Ioc.union ?_
    refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have hgt : T < t := ht.out
    simp only [xExt, ite_eq_right (not_le.mpr hgt)]
    exact (Set.indicator_of_notMem ((hp t hgt.le).not_mem_freeSpace_of_mem_target hxT) _).symm
  have hadm : IsVTOLPathAdmissible fleet i t_i xExt uExt :=
    ⟨by simpa [xExt, htT] using hx0, hxExt_cont, hxExt_safe, huae_ext, hxExt_int, hCost_Ioi⟩
  have hlen : vtolPathLength fleet xExt t_i ≤ T - t_i := by
    rw [vtolPathLength_apply]
    have hcon : EqOn (fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (xExt t))
        (Set.indicator (Ioc t_i T) (fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ))
          (xExt t))) (Ioi t_i) := fun t ht ↦ by
      by_cases hle : t ≤ T
      · rw [Set.indicator_of_mem (show t ∈ Ioc t_i T from ⟨ht, hle⟩)]
      · have hgt : T < t := not_le.mp hle
        rw [Set.indicator_of_notMem (fun hmem : t ∈ Ioc t_i T ↦ hle hmem.2)]
        simp only [xExt, ite_eq_right hle]
        exact Set.indicator_of_notMem ((hp t hgt.le).not_mem_freeSpace_of_mem_target hxT) _
    rw [setIntegral_congr_fun measurableSet_Ioi hcon, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr Ioc_subset_Ioi_self]
    calc ∫ t in Ioc t_i T, Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (xExt t)
        ≤ ∫ _t in Ioc t_i T, (1 : ℝ) :=
          setIntegral_mono_on hCost_Ioc (integrableOn_const measure_Ioc_lt_top.ne)
            measurableSet_Ioc fun t _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
      _ = T - t_i := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le htT]
  exact ⟨hadm, hlen, (vtolShortestPathLen_le hadm).trans hlen⟩

/-- Time-shifted fleet `fleet.shiftTime t₀` translating all time arguments by `t₀` so that
time window `[tMin, tMax]` maps to `[tMin - t₀, tMax - t₀]` (used for `t_min = 0` reduction). -/
def VTOLFleet.shiftTime {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t₀ : ℝ) :
    VTOLFleet n_x N P where
  target := fleet.target
  obstacle p t := fleet.obstacle p (t₀ + t)
  freeSpace t := fleet.freeSpace (t₀ + t)
  ambient t := fleet.ambient (t₀ + t)
  initPos := fleet.initPos
  velocity := fleet.velocity
  tMin i := fleet.tMin i - t₀
  tMax i := fleet.tMax i - t₀
  alpha := fleet.alpha
  bigM := fleet.bigM
  tStar := fleet.tStar - t₀

/-- Path-length invariance under `VTOLFleet.shiftTime`: `d_{shifted}(s) = d(t₀ + s)`. -/
theorem shiftTime_vtolShortestPathLen {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t₀ : ℝ)
    (i : Fin N) (s : ℝ) :
    vtolShortestPathLen (fleet.shiftTime t₀) i s = vtolShortestPathLen fleet i (t₀ + s) := by
  have hshift_eq : ∀ x u : ℝ → EuclideanSpace ℝ (Fin n_x),
      (IsVTOLPathAdmissible (fleet.shiftTime t₀) i s x u ↔
        IsVTOLPathAdmissible fleet i (t₀ + s) (fun t ↦ x (t - t₀)) (fun t ↦ u (t - t₀))) ∧
      vtolPathLength (fleet.shiftTime t₀) x s =
        vtolPathLength fleet (fun t ↦ x (t - t₀)) (t₀ + s) := by
    intro x u
    have hshift : ∀ r, t₀ + (r - t₀) = r := fun r ↦ add_sub_cancel t₀ r
    have hctrl : ∀ r y, vtolControlSet (fleet.shiftTime t₀) r y =
        vtolControlSet fleet (t₀ + r) y := fun _ _ ↦ rfl
    have h0 : x s = fleet.initPos i ↔ x (t₀ + s - t₀) = fleet.initPos i := by simp
    have hcont : ContinuousOn x (Ici s) ↔
        ContinuousOn (fun t ↦ x (t - t₀)) (Ici (t₀ + s)) := by
      refine ⟨fun hx ↦ hx.comp (continuous_id.sub continuous_const).continuousOn
        (fun t ht ↦ by rw [mem_Ici] at ht ⊢; linarith), fun hy ↦ ?_⟩
      exact (hy.comp (continuous_id.const_add t₀).continuousOn
        (fun r hr ↦ by rw [mem_Ici] at hr ⊢; dsimp; linarith)).congr fun r _ ↦ by simp
    have hmem : (∀ r ≥ s, x r ∈ fleet.freeSpace (t₀ + r) ∪ fleet.target) ↔
        (∀ t ≥ t₀ + s, x (t - t₀) ∈ fleet.freeSpace t ∪ fleet.target) :=
      ⟨fun h t ht ↦ by simpa [hshift t] using h (t - t₀) (by linarith),
        fun h r hr ↦ by simpa [add_sub_cancel_left] using h (t₀ + r) (by linarith)⟩
    have hae : (∀ᵐ r ∂volume.restrict (Ici s), u r ∈ vtolControlSet fleet (t₀ + r) (x r)) ↔
        (∀ᵐ t ∂volume.restrict (Ici (t₀ + s)),
          u (t - t₀) ∈ vtolControlSet fleet t (x (t - t₀))) := by
      have mp1 : MeasurePreserving (fun r : ℝ ↦ t₀ + r)
          (volume.restrict (Ici s)) (volume.restrict (Ici (t₀ + s))) :=
        (show (fun r : ℝ ↦ t₀ + r) ⁻¹' Ici (t₀ + s) = Ici s by ext r; simp) ▸
          (measurePreserving_add_left volume t₀).restrict_preimage
            (s := Ici (t₀ + s)) measurableSet_Ici
      have mp2 : MeasurePreserving (fun t : ℝ ↦ t - t₀)
          (volume.restrict (Ici (t₀ + s))) (volume.restrict (Ici s)) :=
        (show (fun t : ℝ ↦ t - t₀) ⁻¹' Ici s = Ici (t₀ + s) by
          ext t; simp [add_comm]) ▸
          (measurePreserving_sub_right volume t₀).restrict_preimage
            (s := Ici s) measurableSet_Ici
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · filter_upwards [mp2.quasiMeasurePreserving.ae h] with t ht
        simpa only [hshift t] using ht
      · filter_upwards [mp1.quasiMeasurePreserving.ae h] with r hr
        simpa only [add_sub_cancel_left] using hr
    have hint : (∀ r ≥ s, IntervalIntegrable u volume s r ∧
          x r = fleet.initPos i + ∫ y in s..r, u y) ↔
        (∀ t ≥ t₀ + s, IntervalIntegrable (fun y ↦ u (y - t₀)) volume (t₀ + s) t ∧
          x (t - t₀) = fleet.initPos i + ∫ y in (t₀ + s)..t, u (y - t₀)) := by
      refine ⟨fun h t ht ↦ ?_, fun h r hr ↦ ?_⟩
      · obtain ⟨hi, heq⟩ := h (t - t₀) (by linarith)
        refine ⟨by simpa [add_comm s t₀] using hi.comp_sub_right t₀, ?_⟩
        rw [heq, intervalIntegral.integral_comp_sub_right u t₀, add_sub_cancel_left]
      · obtain ⟨hi, heq⟩ := h (t₀ + r) (by linarith)
        refine ⟨?_, ?_⟩
        · have hi' := hi.comp_add_right t₀
          simpa [add_comm t₀, add_sub_cancel] using hi'
        · rw [add_sub_cancel_left] at heq
          rw [heq, intervalIntegral.integral_comp_sub_right u t₀, add_sub_cancel_left,
            add_sub_cancel_left]
    have mpIoi : MeasurePreserving (fun r : ℝ ↦ t₀ + r)
        (volume.restrict (Ioi s)) (volume.restrict (Ioi (t₀ + s))) :=
      (show (fun r : ℝ ↦ t₀ + r) ⁻¹' Ioi (t₀ + s) = Ioi s by ext r; simp) ▸
        (measurePreserving_add_left volume t₀).restrict_preimage
          (s := Ioi (t₀ + s)) measurableSet_Ioi
    have hcost_int : IntegrableOn
          (fun r ↦ Set.indicator (fleet.freeSpace (t₀ + r)) (fun _ ↦ (1 : ℝ)) (x r))
          (Ioi s) volume ↔
        IntegrableOn (fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x (t - t₀)))
          (Ioi (t₀ + s)) volume := by
      rw [IntegrableOn, IntegrableOn]
      have hc := mpIoi.integrable_comp_emb (measurableEmbedding_addLeft t₀)
        (g := fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x (t - t₀)))
      simpa only [Function.comp_def, add_sub_cancel_left] using hc
    have hadm_iff : IsVTOLPathAdmissible (fleet.shiftTime t₀) i s x u ↔
        IsVTOLPathAdmissible fleet i (t₀ + s) (fun t ↦ x (t - t₀)) (fun t ↦ u (t - t₀)) := by
      rw [isVTOLPathAdmissible_iff, isVTOLPathAdmissible_iff]
      simp_rw [hctrl]
      dsimp only [VTOLFleet.shiftTime]
      simp only [h0, hcont, hmem, hae, hint, hcost_int]
    have hlen_eq : vtolPathLength (fleet.shiftTime t₀) x s =
        vtolPathLength fleet (fun t ↦ x (t - t₀)) (t₀ + s) := by
      rw [vtolPathLength_apply, vtolPathLength_apply]
      have hint_eq := mpIoi.integral_comp (measurableEmbedding_addLeft t₀)
        (g := fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x (t - t₀)))
      simpa only [VTOLFleet.shiftTime, add_sub_cancel_left] using hint_eq
    exact ⟨hadm_iff, hlen_eq⟩
  rw [vtolShortestPathLen_apply, vtolShortestPathLen_apply]
  congr 1; ext v; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, u, hadm, rfl⟩
    exact ⟨fun t ↦ x (t - t₀), fun t ↦ u (t - t₀),
      (hshift_eq x u).1.mp hadm, (hshift_eq x u).2⟩
  · rintro ⟨x', u', hadm', rfl⟩
    let x := fun r ↦ x' (t₀ + r)
    let u := fun r ↦ u' (t₀ + r)
    have hx_eq : (fun t ↦ x (t - t₀)) = x' := funext fun t ↦ by simp [x]
    have hu_eq : (fun t ↦ u (t - t₀)) = u' := funext fun t ↦ by simp [u]
    have hx := hshift_eq x u
    rw [hx_eq, hu_eq] at hx
    exact ⟨x, u, hx.1.mpr hadm', hx.2.symm⟩

/-- Flight-duration invariance under `VTOLFleet.shiftTime`: `D_{shifted}(s) = D(t₀ + s)`. -/
theorem shiftTime_vtolFlightDuration {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t₀ : ℝ)
    (i : Fin N) (s : ℝ) :
    vtolFlightDuration (fleet.shiftTime t₀) i s = vtolFlightDuration fleet i (t₀ + s) := by
  rw [vtolFlightDuration_apply, vtolFlightDuration_apply, shiftTime_vtolShortestPathLen]
  rfl

/-- Upper-level scheduling feasibility invariance under `VTOLFleet.shiftTime`. -/
theorem shiftTime_isVTOLScheduleFeasible_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t₀ : ℝ)
    (t : Fin N → ℝ) (w : Fin N → Fin N → ℝ) :
    IsVTOLScheduleFeasible (fleet.shiftTime t₀) (fun i ↦ t i - t₀) w ↔
      IsVTOLScheduleFeasible fleet t w := by
  have hdur : ∀ i : Fin N,
      vtolFlightDuration (fleet.shiftTime t₀) i (t i - t₀) = vtolFlightDuration fleet i (t i) :=
    fun i ↦ by
      rw [shiftTime_vtolFlightDuration, add_sub_cancel]
  rw [isVTOLScheduleFeasible_iff, isVTOLScheduleFeasible_iff]
  simp_rw [hdur]
  dsimp only [VTOLFleet.shiftTime]
  simp only [mem_Icc]
  refine and_congr (forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩) (forall₂_congr fun i j ↦ forall_congr' fun _ ↦ ?_)
  constructor
  · rintro ⟨hb, h1, h2⟩; exact ⟨hb, by linarith, by linarith⟩
  · rintro ⟨hb, h1, h2⟩; exact ⟨hb, by linarith, by linarith⟩

/-- Objective shift identity under `VTOLFleet.shiftTime`: shifting start times by `t₀` subtracts
`N * t₀` from `vtolScheduleObj` while preserving minimizers. -/
theorem shiftTime_vtolScheduleObj {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t₀ : ℝ)
    (t : Fin N → ℝ) :
    vtolScheduleObj (fleet.shiftTime t₀) (fun i ↦ t i - t₀) =
      vtolScheduleObj fleet t - (N : ℝ) * t₀ := by
  simp only [vtolScheduleObj_apply]
  have hdur : ∀ i : Fin N,
      vtolFlightDuration (fleet.shiftTime t₀) i (t i - t₀) = vtolFlightDuration fleet i (t i) :=
    fun i ↦ by rw [shiftTime_vtolFlightDuration, add_sub_cancel]
  calc ∑ i : Fin N, (t i - t₀ + (fleet.shiftTime t₀).alpha *
          vtolFlightDuration (fleet.shiftTime t₀) i (t i - t₀))
      = ∑ i : Fin N, ((t i + fleet.alpha * vtolFlightDuration fleet i (t i)) - t₀) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hdur i]; dsimp only [VTOLFleet.shiftTime]; ring
    _ = (∑ i : Fin N, (t i + fleet.alpha * vtolFlightDuration fleet i (t i))) -
          ∑ _i : Fin N, t₀ := Finset.sum_sub_distrib _ _
    _ = vtolScheduleObj fleet t - (N : ℝ) * t₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

end BoundaryAndAssumptions

end Papers.arxiv_2303_03351
