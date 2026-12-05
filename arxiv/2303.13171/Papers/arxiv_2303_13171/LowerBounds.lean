module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13171.AdmissibleMethods
public import Papers.arxiv_2303_13171.EulerUpperBound
public import Papers.arxiv_2303_13171.BrownianBridgeProjection

/-!
# Lower Bounds for Exact Asymptotic Error Behaviour (Section 3, Theorem 2)

This module formalizes the conditional Brownian bridge lower bounds and Theorem 2
(`\label{sec:lower_bound}`, equations `(15)`–`(21)`) of Łukasz Stępień,
*Adaptive step-size control for global approximation of SDEs driven by countably dimensional Wiener
process* (`arXiv:2303.13171v1`, submitted 2023-03-23) under standard Lean axioms:

1. **Master conditional Brownian bridge lower bounds**: establishes
   `l2ProcessNorm_eulerProcess_sub_measurable_ge` and `l2ProcessNorm_sol_sub_measurable_ge` for
   arbitrary jointly Borel measurable reconstructors of discrete Wiener evaluations.
2. **Individual-method and uniform-parameter lower bounds (Theorem 2)**: proves equations `(17)`
   (`err_lower_est_1`), `(18)` (`liminf_cost_err_noneq_gt`), `(19)` (`proof_lower_bound_noneq`),
   `liminf_cost_err_eq_gt`, `proof_lower_bound_eq`, and the sharp uniform-parameter infimum lower
   bounds `th_AC_noneq_uniform_inf` and `th_AC_eq_uniform_inf`.

See `Papers.arxiv_2303_13171.PointwiseInfCounterexample` and `README.md#formalization-notes`
for sharp counterexamples demonstrating why unrestricted pointwise-in-$n$ infima over non-uniform
$n_0(\overline{X})$ thresholds fail `(20)` and `(21)`.

## Main declarations

* `Papers.arxiv_2303_13171.l2ProcessNorm_eulerProcess_sub_measurable_ge`,
  `Papers.arxiv_2303_13171.l2ProcessNorm_sol_sub_measurable_ge`
* `Papers.arxiv_2303_13171.auxMeshCount`, `Papers.arxiv_2303_13171.err_lower_est_1`
* `Papers.arxiv_2303_13171.liminf_cost_err_noneq_gt`,
  `Papers.arxiv_2303_13171.proof_lower_bound_noneq`
* `Papers.arxiv_2303_13171.liminf_cost_err_eq_gt`,
  `Papers.arxiv_2303_13171.proof_lower_bound_eq`
* `Papers.arxiv_2303_13171.th_AC_noneq_uniform_inf`,
  `Papers.arxiv_2303_13171.th_AC_eq_uniform_inf`

## Source correspondence

* `main.tex` (`arXiv:2303.13171v1`, lines 375–487):
  * `\label{eq:euler_minus_cond}`, `\label{eq:err_lower_est_1}`:
    `l2ProcessNorm_eulerProcess_sub_measurable_ge`, `err_lower_est_1`.
  * `\label{eq:err_lower_est_2}`, `\label{eq:proof_lower_bound_noneq}`:
    `liminf_cost_err_noneq_gt`, `proof_lower_bound_noneq`.
  * `\label{eq:err_lower_est_3}`, `\label{eq:proof_lower_bound_eq}`:
    `liminf_cost_err_eq_gt`, `proof_lower_bound_eq`.
  * Theorem 2:
    `th_AC_noneq_uniform_inf`, `th_AC_eq_uniform_inf`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 2 (`\label{th:AC_noneq}`,
`main.tex:462-471`): in `\label{eq:bar_kn}` (`main.tex:343`), the threshold $n_0(\overline{X})$
depends on the method $\overline{X}$, so an unrestricted pointwise-in-$n$ infimum over all
$\overline{X} \in \chi_{noneq}^{\bar{M}}$ (or $\chi_{eq}^{\bar{M}}$) violates `(20)` and `(21)` on
concrete admissible SDE coefficients (see `PointwiseInfCounterexample.lean`). Both individual-method
lower bounds (`proof_lower_bound_noneq`, `proof_lower_bound_eq`) and uniform-parameter
pointwise-infimum lower bounds (`th_AC_noneq_uniform_inf`, `th_AC_eq_uniform_inf`) hold
unconditionally whenever $\sigma \not\equiv 0$ on $[0, T]$.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_13171

/-! ### Section 1: Measurable Euler interpolant map and master conditional bridge lower bound -/

section BridgeLowerBound

private noncomputable def localSubIdx {T : ℝ} (π : TimePartition T) (t : ℝ) : ℕ := by
  classical
  let S := (Finset.range π.steps).filter (fun j ↦ π.grid j ≤ t)
  exact if h : S.Nonempty then S.max' h else 0

private lemma localSubIdx_lt {T : ℝ} (π : TimePartition T) (t : ℝ) :
    localSubIdx π t < π.steps := by
  classical
  dsimp only [localSubIdx]
  split_ifs with h
  · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
  · exact π.pos_steps

private lemma mem_localSubIdx {T : ℝ} (π : TimePartition T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    t ∈ Icc (π.grid (localSubIdx π t)) (π.grid (localSubIdx π t + 1)) := by
  classical
  have hne : ((Finset.range π.steps).filter (fun j ↦ π.grid j ≤ t)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr π.pos_steps, π.grid_zero ▸ ht.1⟩⟩
  have hidx : localSubIdx π t =
      ((Finset.range π.steps).filter (fun j ↦ π.grid j ≤ t)).max' hne := by
    dsimp only [localSubIdx]; rw [dite_eq_left hne]
  have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
  rw [← hidx] at hmem
  refine ⟨hmem.2, ?_⟩
  have hlt : localSubIdx π t < π.steps := Finset.mem_range.mp hmem.1
  rcases lt_or_eq_of_le (show localSubIdx π t + 1 ≤ π.steps by omega) with hlt1 | heq1
  · by_contra hgt; push Not at hgt
    have hmem1 : localSubIdx π t + 1 ∈ (Finset.range π.steps).filter (fun j ↦ π.grid j ≤ t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt1, hgt.le⟩
    have hle := Finset.le_max' _ _ hmem1
    rw [← hidx] at hle; omega
  · rw [heq1, π.grid_last]; exact ht.2

/-- Finite-dimensional deterministic node reconstruction map from `v : Fin M × Fin π.steps → ℝ`. -/
noncomputable def eulerNodeMap (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ)
    {T : ℝ} (π : TimePartition T) (v : Fin M × Fin π.steps → ℝ) : ℕ → ℝ
  | 0 => x₀
  | j + 1 =>
      let prev := eulerNodeMap a σ x₀ M π v j
      let w_eval (m i : ℕ) : ℝ :=
        if hm : m < M then
          if hi : 0 < i ∧ i ≤ π.steps then v (⟨m, hm⟩, ⟨i - 1, by omega⟩) else 0
        else 0
      prev + a (π.grid j) prev * (π.grid (j + 1) - π.grid j) +
        ∑ m ∈ Finset.range M, σ (π.grid j) m * (w_eval m (j + 1) - w_eval m j)

/-- Finite-dimensional measurable reconstruction map `(v, t) ↦ eulerInterpMap ... (v, t)` for the
piecewise-linear Euler interpolant given `gridWienerVec`. -/
noncomputable def eulerInterpMap (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ)
    {T : ℝ} (π : TimePartition T) (q : (Fin M × Fin π.steps → ℝ) × ℝ) : ℝ :=
  let j := localSubIdx π q.2
  ((π.grid (j + 1) - q.2) / (π.grid (j + 1) - π.grid j)) * eulerNodeMap a σ x₀ M π q.1 j +
    ((q.2 - π.grid j) / (π.grid (j + 1) - π.grid j)) * eulerNodeMap a σ x₀ M π q.1 (j + 1)

/-- Measurability of `eulerInterpMap` on `(Fin M × Fin π.steps → ℝ) × ℝ`. -/
theorem measurable_eulerInterpMap {T C₁ : ℝ} {a : ℝ → ℝ → ℝ}
    (ha : DriftHypotheses T C₁ a) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ)
    (π : TimePartition T) :
    Measurable (eulerInterpMap a σ x₀ M π) := by
  have hnode_meas : ∀ j ≤ π.steps,
      Measurable (fun v : Fin M × Fin π.steps → ℝ ↦ eulerNodeMap a σ x₀ M π v j) := by
    intro j hj
    induction j with
    | zero => exact measurable_const
    | succ j ih =>
      have hj_lt : j < π.steps := Nat.lt_of_succ_le hj
      have ha_cont : Continuous (a (π.grid j)) :=
        (ha.contDiff_x (π.grid j) (π.grid_mem_Icc hj_lt.le)).continuous
      have hw_meas (m i : ℕ) : Measurable (fun v : Fin M × Fin π.steps → ℝ ↦
          if hm : m < M then
            if hi : 0 < i ∧ i ≤ π.steps then v (⟨m, hm⟩, ⟨i - 1, by omega⟩) else 0
          else 0) := by
        split_ifs
        · exact measurable_pi_apply _
        · exact measurable_const
        · exact measurable_const
      dsimp only [eulerNodeMap]
      exact (((ih hj_lt.le).add ((ha_cont.measurable.comp (ih hj_lt.le)).mul_const _)).add
        (Finset.measurable_sum _ fun m _ ↦
          measurable_const.mul ((hw_meas m (j + 1)).sub (hw_meas m j))))
  have hidx_meas : Measurable (fun q : (Fin M × Fin π.steps → ℝ) × ℝ ↦ localSubIdx π q.2) := by
    classical
    have hstep (k : ℕ) : Measurable
        (fun t : ℝ ↦
          let S := (Finset.range k).filter (fun j ↦ π.grid j ≤ t)
          if h : S.Nonempty then S.max' h else 0) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have heq : (fun t : ℝ ↦
            let S := (Finset.range (k + 1)).filter (fun j ↦ π.grid j ≤ t)
            if h : S.Nonempty then S.max' h else 0) =
            fun t : ℝ ↦ if π.grid k ≤ t then k else
              let S := (Finset.range k).filter (fun j ↦ π.grid j ≤ t)
              if h : S.Nonempty then S.max' h else 0 := by
          ext t; dsimp only
          by_cases hkt : π.grid k ≤ t
          · have hmem : k ∈ (Finset.range (k + 1)).filter (fun j ↦ π.grid j ≤ t) :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), hkt⟩
            have hne : ((Finset.range (k + 1)).filter (fun j ↦ π.grid j ≤ t)).Nonempty :=
              ⟨k, hmem⟩
            rw [dite_eq_left hne, ite_eq_left_iff.mpr fun h ↦ absurd hkt h]
            exact le_antisymm
              (Finset.max'_le _ _ _ fun j hj ↦
                Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
              (Finset.le_max' _ _ hmem)
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkt]
            have hfilt : (Finset.range (k + 1)).filter (fun j ↦ π.grid j ≤ t) =
                (Finset.range k).filter (fun j ↦ π.grid j ≤ t) := by
              rw [Finset.range_add_one, Finset.filter_insert,
                ite_eq_right_iff.mpr fun h ↦ absurd h hkt]
            simp_rw [hfilt]
        rw [heq]
        exact Measurable.ite measurableSet_Ici measurable_const ih
    exact (hstep π.steps).comp measurable_snd
  have heq : eulerInterpMap a σ x₀ M π = fun q ↦
      ∑ j ∈ Finset.range π.steps,
        if localSubIdx π q.2 = j then
          ((π.grid (j + 1) - q.2) / (π.grid (j + 1) - π.grid j)) *
            eulerNodeMap a σ x₀ M π q.1 j +
          ((q.2 - π.grid j) / (π.grid (j + 1) - π.grid j)) *
            eulerNodeMap a σ x₀ M π q.1 (j + 1)
        else 0 := by
    ext q
    rw [Finset.sum_eq_single (localSubIdx π q.2)]
    · simp [eulerInterpMap]
    · intro j _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
    · intro hnot; exact absurd (Finset.mem_range.mpr (localSubIdx_lt π q.2)) hnot
  rw [heq]
  refine Finset.measurable_sum _ fun j hj ↦ ?_
  have hj_lt : j < π.steps := Finset.mem_range.mp hj
  refine Measurable.ite (hidx_meas (measurableSet_singleton j)) ?_ measurable_const
  exact ((((measurable_const.sub measurable_snd).div_const _).mul
      ((hnode_meas j hj_lt.le).comp measurable_fst)).add
    (((measurable_snd.sub measurable_const).div_const _).mul
      ((hnode_meas (j + 1) (Nat.succ_le_of_lt hj_lt)).comp measurable_fst)))

/-- Almost-everywhere agreement of `eulerInterp` with `eulerInterpMap (gridWienerVec ..., t)` for
all `t ∈ Icc 0 T`. -/
theorem eulerInterp_ae_eq_eulerInterpMap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) {T : ℝ}
    (π : TimePartition T) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      eulerInterp W a σ x₀ M π t ω =
        eulerInterpMap a σ x₀ M π (gridWienerVec W M π.steps π.grid ω, t) := by
  have hW0_ae : ∀ᵐ ω ∂P, ∀ m : ℕ, W m 0 ω = 0 :=
    ae_all_iff.mpr fun m ↦ (hW.isBrownianReal m).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [hW0_ae] with ω hω0 t ht
  have hnode_eq : ∀ j ≤ π.steps,
      eulerNode W a σ x₀ M π j ω =
        eulerNodeMap a σ x₀ M π (gridWienerVec W M π.steps π.grid ω) j := by
    intro j hj
    induction j with
    | zero => rw [eulerNode_zero]; rfl
    | succ j ih =>
      have hj_lt : j < π.steps := Nat.lt_of_succ_le hj
      rw [eulerNode_succ]
      dsimp only [eulerNodeMap]
      rw [ih hj_lt.le]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < M := Finset.mem_range.mp hm
      congr 1
      have h1 : (if hm' : m < M then
          if hi : 0 < j + 1 ∧ j + 1 ≤ π.steps then
            gridWienerVec W M π.steps π.grid ω (⟨m, hm'⟩, ⟨j + 1 - 1, by omega⟩)
          else 0
        else 0) = W m (π.grid (j + 1)).toNNReal ω := by
        rw [dite_eq_left hm_lt, dite_eq_left ⟨Nat.succ_pos j, hj⟩]
        simp
      have h0 : (if hm' : m < M then
          if hi : 0 < j ∧ j ≤ π.steps then
            gridWienerVec W M π.steps π.grid ω (⟨m, hm'⟩, ⟨j - 1, by omega⟩)
          else 0
        else 0) = W m (π.grid j).toNNReal ω := by
        rw [dite_eq_left hm_lt]
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · rw [dite_eq_right (by omega), π.grid_zero, Real.toNNReal_zero, hω0 m]
        · rw [dite_eq_left ⟨hj_pos, hj_lt.le⟩, gridWienerVec_apply, Nat.sub_add_cancel hj_pos]
      rw [h1, h0]
  let j := localSubIdx π t
  have hj_lt : j < π.steps := localSubIdx_lt π t
  have hj_mem : t ∈ Icc (π.grid j) (π.grid (j + 1)) := mem_localSubIdx π ht
  have hne : π.grid (j + 1) - π.grid j ≠ 0 := (π.step_pos hj_lt).ne'
  rw [eulerInterp_eq_on_subinterval W a σ x₀ M π hj_lt hj_mem ω]
  dsimp only [eulerInterpMap]
  change _ = ((π.grid (j + 1) - t) / (π.grid (j + 1) - π.grid j)) * _ +
    ((t - π.grid j) / (π.grid (j + 1) - π.grid j)) * _
  rw [← hnode_eq j hj_lt.le, ← hnode_eq (j + 1) (Nat.succ_le_of_lt hj_lt), eulerNode_succ]
  field_simp [hne]
  ring

/-- Conditional bridge lower bound for `eulerProcess`: for any partition `π` and any Borel
measurable reconstructor `Ψ` of `(gridWienerVec W M π.steps π.grid, t)`,
`((1/6) * ∑ j < π.steps, ‖projL2 M (σ (π.grid j))‖^2 * (Δt_j)^2)^(1/2) ≤
‖eulerProcess - Ψ(gridWienerVec, ·)‖₂`. -/
theorem l2ProcessNorm_eulerProcess_sub_measurable_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (M : ℕ) (π : TimePartition T)
    {Ψ : (Fin M × Fin π.steps → ℝ) × ℝ → ℝ} (hΨ : Measurable Ψ)
    (hY : MemLp (fun p : Ω × ℝ ↦ Ψ (gridWienerVec W M π.steps π.grid p.1, p.2)) 2
      (P.prod (volume.restrict (Ioc 0 T)))) :
    Real.sqrt ((1 / 6 : ℝ) * ∑ j ∈ range π.steps,
        ‖projL2 M (σ (π.grid j))‖ ^ 2 * (π.grid (j + 1) - π.grid j) ^ 2) ≤
      l2ProcessNorm P T (fun t ω ↦
        eulerProcess W a σ x₀ M π t ω -
          Ψ (gridWienerVec W M π.steps π.grid ω, t)) := by
  have := hW.isProbabilityMeasure
  set μ : Measure (Ω × ℝ) := P.prod (volume.restrict (Ioc 0 T))
  let wEval : (Fin M × Fin π.steps → ℝ) → ℕ → ℕ → ℝ := fun v m i ↦
    if hm : m < M then
      if hi : 0 < i ∧ i ≤ π.steps then
        v (⟨m, hm⟩, ⟨i - 1, by omega⟩)
      else 0
    else 0
  let Ψ_cond : (Fin M × Fin π.steps → ℝ) × ℝ → ℝ := fun q ↦
    ∑ j ∈ range π.steps,
      if π.grid (j + 1) ≤ q.2 then
        ∑ m ∈ range M, σ (π.grid j) m * (wEval q.1 m (j + 1) - wEval q.1 m j)
      else if π.grid j < q.2 then
        ∑ m ∈ range M, σ (π.grid j) m *
          (((q.2 - π.grid j) / (π.grid (j + 1) - π.grid j)) *
            (wEval q.1 m (j + 1) - wEval q.1 m j))
      else 0
  have hΨ_cond : Measurable Ψ_cond := by
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    have hw_meas (m i : ℕ) : Measurable (fun q : (Fin M × Fin π.steps → ℝ) × ℝ ↦
        wEval q.1 m i) := by
      dsimp only [wEval]
      split_ifs
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact measurable_const
      · exact measurable_const
    refine Measurable.ite (measurable_snd measurableSet_Ici) ?_ ?_
    · exact Finset.measurable_sum _ fun m _ ↦
        measurable_const.mul ((hw_meas m (j + 1)).sub (hw_meas m j))
    · refine Measurable.ite (measurable_snd measurableSet_Ioi) ?_ measurable_const
      exact Finset.measurable_sum _ fun m _ ↦
        measurable_const.mul ((((measurable_snd.sub measurable_const).div_const _)).mul
          ((hw_meas m (j + 1)).sub (hw_meas m j)))
  have hW0_ae : ∀ᵐ ω ∂P, ∀ m : ℕ, W m 0 ω = 0 :=
    ae_all_iff.mpr fun m ↦ (hW.isBrownianReal m).toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hcond_ae : ∀ᵐ ω ∂P, ∀ t : ℝ,
      gridCondEulerDiff W M π.steps π.grid σ t ω =
        Ψ_cond (gridWienerVec W M π.steps π.grid ω, t) := by
    filter_upwards [hW0_ae] with ω hω0 t
    rw [gridCondEulerDiff_def]
    dsimp only [Ψ_cond]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < π.steps := mem_range.mp hj
    have hw_eq (i : ℕ) (hi : i ≤ π.steps) (m : ℕ) (hm : m < M) :
        wEval (gridWienerVec W M π.steps π.grid ω) m i = W m (π.grid i).toNNReal ω := by
      dsimp only [wEval]
      rw [dite_eq_left hm]
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · rw [dite_eq_right (by omega), π.grid_zero, Real.toNNReal_zero, hω0 m]
      · rw [dite_eq_left ⟨hi_pos, hi⟩, gridWienerVec_apply, Nat.sub_add_cancel hi_pos]
    split_ifs
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hw_eq (j + 1) (Nat.succ_le_of_lt hj_lt) m (mem_range.mp hm),
        hw_eq j hj_lt.le m (mem_range.mp hm)]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hw_eq (j + 1) (Nat.succ_le_of_lt hj_lt) m (mem_range.mp hm),
        hw_eq j hj_lt.le m (mem_range.mp hm)]
    · rfl
  let Ψ_tot : (Fin M × Fin π.steps → ℝ) × ℝ → ℝ := fun q ↦
    Ψ q - eulerInterpMap a σ x₀ M π q + Ψ_cond q
  have hΨ_tot : Measurable Ψ_tot :=
    (hΨ.sub (measurable_eulerInterpMap ha σ x₀ M π)).add hΨ_cond
  obtain ⟨hEcond_mem, hD_mem⟩ :=
    memLp_gridCondEulerDiff_and_bridge hW M π.steps π.grid_zero π.grid_last π.strictMono σ
  have hinterp_mem := memLp_prod_eulerInterp hW ha hσ x₀ M π
  have hinterp_map_mem : MemLp (fun p : Ω × ℝ ↦
      eulerInterpMap a σ x₀ M π (gridWienerVec W M π.steps π.grid p.1, p.2)) 2 μ := by
    refine hinterp_mem.ae_eq ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (eulerInterp_ae_eq_eulerInterpMap hW a σ x₀ M π),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp hpt
    exact hp p.2 (Ioc_subset_Icc_self hpt)
  have hcond_map_mem : MemLp (fun p : Ω × ℝ ↦
      Ψ_cond (gridWienerVec W M π.steps π.grid p.1, p.2)) 2 μ := by
    refine hEcond_mem.ae_eq ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcond_ae] with p hp
    exact hp p.2
  have htot_mem : MemLp (fun p : Ω × ℝ ↦
      Ψ_tot (gridWienerVec W M π.steps π.grid p.1, p.2)) 2 μ :=
    (hY.sub hinterp_map_mem).add hcond_map_mem
  have htot_mem_Icc : MemLp (fun p : Ω × ℝ ↦
      Ψ_tot (gridWienerVec W M π.steps π.grid p.1, p.2)) 2
      (P.prod (volume.restrict (Icc 0 T))) := by
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have horth := l2ProcessNormSq_gridEulerDiff_sub_measurable_ge hW M π.steps π.grid_zero
    π.grid_last π.strictMono σ hΨ_tot htot_mem_Icc
  rw [l2ProcessNormSq_gridEulerDiff_sub_cond hW M π.steps π.grid_zero π.grid_last
    π.strictMono σ] at horth
  have hE_mem := memLp_prod_eulerProcess hW ha hσ x₀ M π
  have hG_mem : MemLp (fun p : Ω × ℝ ↦
      gridEulerDiff W M π.steps π.grid σ p.2 p.1) 2 μ := by
    have heq : (fun p : Ω × ℝ ↦ gridEulerDiff W M π.steps π.grid σ p.2 p.1) =
        fun p ↦ (gridEulerDiff W M π.steps π.grid σ p.2 p.1 -
          gridCondEulerDiff W M π.steps π.grid σ p.2 p.1) +
          gridCondEulerDiff W M π.steps π.grid σ p.2 p.1 := by ext p; ring
    rw [heq]; exact hD_mem.add hEcond_mem
  have hsq_eq : l2ProcessNormSq P T (fun t ω ↦
      gridEulerDiff W M π.steps π.grid σ t ω -
        Ψ_tot (gridWienerVec W M π.steps π.grid ω, t)) =
      l2ProcessNormSq P T (fun t ω ↦
        eulerProcess W a σ x₀ M π t ω -
          Ψ (gridWienerVec W M π.steps π.grid ω, t)) := by
    rw [l2ProcessNormSq_eq_integral_prod hσ.pos_T.le (hG_mem.sub htot_mem),
      l2ProcessNormSq_eq_integral_prod hσ.pos_T.le (hE_mem.sub hY)]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (eulerInterp_ae_eq_eulerInterpMap hW a σ x₀ M π),
      Measure.quasiMeasurePreserving_fst.ae hcond_ae,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp_int hp_cond hp_t
    have hid := eulerProcess_sub_eulerInterp_eq W a σ x₀ M π (Ioc_subset_Icc_self hp_t) p.1
    dsimp only [Ψ_tot]
    rw [← hp_int p.2 (Ioc_subset_Icc_self hp_t), ← hp_cond p.2]
    congr 1
    linarith
  rw [hsq_eq] at horth
  rw [l2ProcessNorm_def]
  exact Real.sqrt_le_sqrt horth

/-- Master global $L^2(\Omega \times [0, T])$ lower bound against `sol`: for any `M : ℕ`,
`π : TimePartition T`, and Borel measurable reconstructor `Ψ` of `(gridWienerVec, t)`,
`‖X - Ψ(gridWienerVec, ·)‖₂ ≥ ((1/6) * ∑ ‖σ^M(t_j)‖^2 (Δt_j)^2)^(1/2) -
√T * K * (π.meshSize + δ M)`. -/
theorem l2ProcessNorm_sol_sub_measurable_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ) (π : TimePartition T)
      {Ψ : (Fin M × Fin π.steps → ℝ) × ℝ → ℝ},
      Measurable Ψ →
      MemLp (fun p : Ω × ℝ ↦ Ψ (gridWienerVec W M π.steps π.grid p.1, p.2)) 2
        (P.prod (volume.restrict (Ioc 0 T))) →
      Real.sqrt ((1 / 6 : ℝ) * ∑ j ∈ range π.steps,
          ‖projL2 M (σ (π.grid j))‖ ^ 2 * (π.grid (j + 1) - π.grid j) ^ 2) -
        Real.sqrt T * K * (π.meshSize + δ M) ≤
        l2ProcessNorm P T (fun t ω ↦
          sol ℱ W P T a σ x₀ t ω - Ψ (gridWienerVec W M π.steps π.grid ω, t)) := by
  have := hW.isProbabilityMeasure
  obtain ⟨K, hK_pos, hK⟩ := l2ProcessNorm_sol_sub_eulerProcess_le hW ha hσ x₀
  refine ⟨K, hK_pos, fun M π {Ψ} hΨ hY ↦ ?_⟩
  have hbridge := l2ProcessNorm_eulerProcess_sub_measurable_ge hW ha hσ x₀ M π hΨ hY
  have hX_mem := memLp_prod_sol hW ha hσ x₀
  have hE_mem := memLp_prod_eulerProcess hW ha hσ x₀ M π
  have htri := l2ProcessNorm_sub_le hσ.pos_T.le
    (X := eulerProcess W a σ x₀ M π)
    (Y := sol ℱ W P T a σ x₀)
    (Z := fun t ω ↦ Ψ (gridWienerVec W M π.steps π.grid ω, t))
    (hE_mem.sub hX_mem) (hX_mem.sub hY)
  rw [l2ProcessNorm_sub_comm P T (eulerProcess W a σ x₀ M π) (sol ℱ W P T a σ x₀)] at htri
  linarith [hK M π]

end BridgeLowerBound

/-! ### Section 2: Proof of Theorem 2 -/

section Theorem2

/-- Auxiliary equidistant mesh count $m_k = \max(1, \lfloor k^{3/4} \rfloor)$ satisfying
$k^{1/2} / m_k \to 0$ and $m_k / k \to 0$ as $k \to \infty$ (`main.tex:380-381`). -/
noncomputable def auxMeshCount (k : ℕ) : ℕ :=
  max 1 ⌊(k : ℝ) ^ (3 / 4 : ℝ)⌋₊

/-- Positivity of `auxMeshCount k`. -/
theorem auxMeshCount_pos (k : ℕ) : 0 < auxMeshCount k :=
  lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)

private lemma auxMeshCount_bounds {k : ℕ} (hk : 4 ≤ k) :
    (k : ℝ) ^ (3 / 4 : ℝ) / 2 ≤ (auxMeshCount k : ℝ) ∧
      (auxMeshCount k : ℝ) ≤ (k : ℝ) ^ (3 / 4 : ℝ) := by
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h4_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num) |>.mpr (by norm_num)
  have hge2 : (2 : ℝ) ≤ (k : ℝ) ^ (3 / 4 : ℝ) := by
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := h4_half.symm
      _ ≤ (4 : ℝ) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ (k : ℝ) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hk_real (by norm_num)
  have hfloor_ge1 : 1 ≤ ⌊(k : ℝ) ^ (3 / 4 : ℝ)⌋₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
  have haux_eq : auxMeshCount k = ⌊(k : ℝ) ^ (3 / 4 : ℝ)⌋₊ :=
    max_eq_right hfloor_ge1
  rw [haux_eq]
  have hlt := Nat.lt_floor_add_one ((k : ℝ) ^ (3 / 4 : ℝ))
  have hle := Nat.floor_le (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (3 / 4 : ℝ))
  exact ⟨by linarith, hle⟩

private lemma sqrt_div_auxMeshCount_le {k : ℕ} (hk : 4 ≤ k) :
    Real.sqrt (k : ℝ) / (auxMeshCount k : ℝ) ≤ 2 * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨hlow, -⟩ := auxMeshCount_bounds hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hrpow_pos : (0 : ℝ) < (k : ℝ) ^ (3 / 4 : ℝ) / 2 :=
    div_pos (Real.rpow_pos_of_pos hk_pos _) zero_lt_two
  calc Real.sqrt (k : ℝ) / (auxMeshCount k : ℝ)
      ≤ (k : ℝ) ^ (1 / 2 : ℝ) / ((k : ℝ) ^ (3 / 4 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hrpow_pos hlow
    _ = 2 * ((k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 4 : ℝ))) := by
        rw [Real.rpow_neg hk_pos.le]; field_simp
    _ = 2 * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hk_pos]; norm_num

private lemma auxMeshCount_div_le {k : ℕ} (hk : 4 ≤ k) :
    (auxMeshCount k : ℝ) / (k : ℝ) ≤ (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨-, hhigh⟩ := auxMeshCount_bounds hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  calc (auxMeshCount k : ℝ) / (k : ℝ)
      ≤ (k : ℝ) ^ (3 / 4 : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right hhigh hk_pos.le
    _ = (k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, div_eq_mul_inv]
    _ = (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hk_pos]; norm_num

private lemma inv_auxMeshCount_le {k : ℕ} (hk : 4 ≤ k) :
    1 / (auxMeshCount k : ℝ) ≤ 2 * (k : ℝ) ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨hlow, -⟩ := auxMeshCount_bounds hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hrpow_pos : (0 : ℝ) < (k : ℝ) ^ (3 / 4 : ℝ) / 2 :=
    div_pos (Real.rpow_pos_of_pos hk_pos _) zero_lt_two
  calc 1 / (auxMeshCount k : ℝ)
      ≤ 1 / ((k : ℝ) ^ (3 / 4 : ℝ) / 2) := one_div_le_one_div_of_le hrpow_pos hlow
    _ = 2 * (k : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [Real.rpow_neg hk_pos.le]; field_simp

/-- Equation `(17)` (`\label{eq:err_lower_est_1}`, `main.tex:414-421`): for any admissible method
`alg ∈ \chi_{noneq}`, with augmented partition
`\widetilde{\Delta}_n = \bar{\Delta}_n \cup \Delta_{m_n}^{eq}`, there exist constants `D₁, D₂ > 0`
independent of `n` and `alg` such that
`‖X - alg.eval n‖₂ ≥ ((1/6) ∑ ‖σ^{M_n}(t̃_j)‖^2 (Δt̃_j)^2)^(1/2) - D₁ / m_n - D₂ * δ(M_n)`. -/
theorem err_lower_est_1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ D₁ > 0, ∃ D₂ > 0, ∀ (alg : AdmissibleMethod W P T δ) (n : ℕ),
      let m_n := auxMeshCount (alg.π n).steps
      let π_tilde := unionPartition (alg.π n)
        (equidistantPartition hσ.pos_T m_n (auxMeshCount_pos _))
      Real.sqrt ((1 / 6 : ℝ) * ∑ j ∈ range π_tilde.steps,
          ‖projL2 (alg.M n) (σ (π_tilde.grid j))‖ ^ 2 *
            (π_tilde.grid (j + 1) - π_tilde.grid j) ^ 2) -
        D₁ * (m_n : ℝ)⁻¹ - D₂ * δ (alg.M n) ≤
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) := by
  obtain ⟨K, hK_pos, hK⟩ := l2ProcessNorm_sol_sub_measurable_ge hW ha hσ x₀
  let D₁ : ℝ := Real.sqrt T * K * T
  let D₂ : ℝ := Real.sqrt T * K
  have hD₁ : 0 < D₁ := by positivity [hσ.pos_T]
  have hD₂ : 0 < D₂ := by positivity [hσ.pos_T]
  refine ⟨D₁, hD₁, D₂, hD₂, fun alg n ↦ ?_⟩
  intro m_n π_tilde
  let π_eq := equidistantPartition hσ.pos_T m_n (auxMeshCount_pos _)
  let Ψ_ref : (Fin (alg.M n) × Fin π_tilde.steps → ℝ) × ℝ → ℝ := fun q ↦
    alg.Φ n (refineWienerVec (alg.M n) (alg.π n) π_eq q.1, q.2)
  have hΨ_ref : Measurable Ψ_ref :=
    (alg.measurable_Φ n).comp
      (((measurable_refineWienerVec (alg.M n) (alg.π n) π_eq).comp measurable_fst).prodMk
        measurable_snd)
  have heval_eq : (fun p : Ω × ℝ ↦
      Ψ_ref (gridWienerVec W (alg.M n) π_tilde.steps π_tilde.grid p.1, p.2)) =
      fun p : Ω × ℝ ↦
        alg.Φ n (gridWienerVec W (alg.M n) (alg.π n).steps (alg.π n).grid p.1, p.2) := by
    ext p
    dsimp only [Ψ_ref]
    rw [refineWienerVec_gridWienerVec]
  have hY_ref : MemLp (fun p : Ω × ℝ ↦
      Ψ_ref (gridWienerVec W (alg.M n) π_tilde.steps π_tilde.grid p.1, p.2)) 2
      (P.prod (volume.restrict (Ioc 0 T))) := by
    rw [heval_eq]
    exact alg.memLp_eval n
  have hlow := hK (alg.M n) π_tilde hΨ_ref hY_ref
  have hnorm_eq : l2ProcessNorm P T (fun t ω ↦
      sol ℱ W P T a σ x₀ t ω -
        Ψ_ref (gridWienerVec W (alg.M n) π_tilde.steps π_tilde.grid ω, t)) =
      l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) := by
    congr 1; ext t ω
    dsimp only [Ψ_ref]
    rw [AdmissibleMethod.eval_apply, refineWienerVec_gridWienerVec]
  rw [hnorm_eq] at hlow
  have hmesh_le : π_tilde.meshSize ≤ T * (m_n : ℝ)⁻¹ := by
    calc π_tilde.meshSize ≤ π_eq.meshSize := unionPartition_meshSize_le_right (alg.π n) π_eq
      _ = T / (m_n : ℝ) := equidistantPartition_meshSize hσ.pos_T m_n (auxMeshCount_pos _)
      _ = T * (m_n : ℝ)⁻¹ := div_eq_mul_inv T (m_n : ℝ)
  have hpen : Real.sqrt T * K * (π_tilde.meshSize + δ (alg.M n)) ≤
      D₁ * (m_n : ℝ)⁻¹ + D₂ * δ (alg.M n) := by
    dsimp only [D₁, D₂]
    calc Real.sqrt T * K * (π_tilde.meshSize + δ (alg.M n))
        ≤ Real.sqrt T * K * (T * (m_n : ℝ)⁻¹ + δ (alg.M n)) := by gcongr
      _ = Real.sqrt T * K * T * (m_n : ℝ)⁻¹ + Real.sqrt T * K * δ (alg.M n) := by ring
  linarith

/-- Quantitative uniform lower bound on `((alg.π n).steps : ℝ)^(1/2) * ‖X - alg.eval n‖₂` that
depends on `alg` **only** through `(M, Cbar₁, Cbar₂)` whenever `n ≥ n₀` and `4 ≤ Cbar₂ * √n`. -/
private lemma uniform_step_err_lower_noneq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (M : ℕ → ℕ) (hM : M ∈ admissibleTruncations δ)
    {Cbar₁ Cbar₂ : ℝ} (hCbar₁ : 0 < Cbar₁) (hCbar₂ : 0 < Cbar₂) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ (alg : AdmissibleMethod W P T δ),
        alg.M = M →
        Cbar₂ * Real.sqrt (n : ℝ) ≤ ((alg.π n).steps : ℝ) →
        ((alg.π n).steps : ℝ) ≤ Cbar₁ * (n : ℝ) →
        constNoneq T σ - err n ≤
          Real.sqrt ((alg.π n).steps : ℝ) *
            l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) := by
  obtain ⟨D₁, hD₁, D₂, hD₂, herr1⟩ := err_lower_est_1 hW ha hσ x₀
  let q_min (n : ℕ) : ℝ := Cbar₂ * Real.sqrt (n : ℝ)
  have hq_top : Tendsto q_min atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.sqrt x) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max 0 b ^ 2, fun x hx ↦ ?_⟩
      calc b ≤ max 0 b := le_max_right 0 b
        _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    exact (h1.comp tendsto_natCast_atTop_atTop).const_mul_atTop hCbar₂
  let r1 (n : ℕ) : ℝ := q_min n ^ (-(1 / 4 : ℝ))
  let r3 (n : ℕ) : ℝ := q_min n ^ (-(3 / 4 : ℝ))
  have hr1_lim : Tendsto r1 atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hq_top
  have hr3_lim : Tendsto r3 atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hq_top
  obtain ⟨_, hM_top, hM_prod⟩ := mem_admissibleTruncations_iff.mp hM
  have hδM_lim : Tendsto (fun n : ℕ ↦ δ (M n)) atTop (𝓝 0) := hσ.decay.tendsto.comp hM_top
  let I1 : ℝ := ∫ s in (0 : ℝ)..T, ‖σ s‖
  let rem_int (n : ℕ) : ℝ := (1 / Real.sqrt 6) * (C₂ * T * (2 * T * r3 n + δ (M n)))
  let ratio_low (n : ℕ) : ℝ := Real.sqrt (1 / (1 + r1 n))
  let err (n : ℕ) : ℝ :=
    (1 - ratio_low n) * constNoneq T σ + rem_int n +
      2 * D₁ * r1 n + D₂ * Real.sqrt Cbar₁ * (Real.sqrt (n : ℝ) * δ (M n))
  have hratio_lim : Tendsto ratio_low atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ 1 / (1 + r1 n)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hr1_lim) (by norm_num)
    rw [add_zero, div_one] at h1
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp h1
    rw [Real.sqrt_one] at hsq
    exact hsq.congr fun _ ↦ rfl
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    have hrem_lim : Tendsto rem_int atTop (𝓝 0) := by
      have h := ((hr3_lim.const_mul (2 * T)).add hδM_lim).const_mul (C₂ * T)
      have h' := h.const_mul (1 / Real.sqrt 6)
      simpa [rem_int] using h'
    have hp1 : Tendsto (fun n : ℕ ↦ (1 - ratio_low n) * constNoneq T σ) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio_lim).mul_const (constNoneq T σ)
    have hp2 : Tendsto (fun n : ℕ ↦ 2 * D₁ * r1 n) atTop (𝓝 0) := by
      simpa using hr1_lim.const_mul (2 * D₁)
    have hp3 : Tendsto (fun n : ℕ ↦ D₂ * Real.sqrt Cbar₁ * (Real.sqrt (n : ℝ) * δ (M n)))
        atTop (𝓝 0) := by
      simpa using hM_prod.const_mul (D₂ * Real.sqrt Cbar₁)
    simpa [err] using ((hp1.add hrem_lim).add hp2).add hp3
  refine ⟨err, herr_lim, ?_⟩
  filter_upwards [hq_top.eventually_ge_atTop 4] with n hqn4 alg hM_eq hk_low hk_high
  have hk_ge4_real : (4 : ℝ) ≤ ((alg.π n).steps : ℝ) := hqn4.trans hk_low
  have hk_ge4 : 4 ≤ (alg.π n).steps := by exact_mod_cast hk_ge4_real
  have hqn_pos : 0 < q_min n := by linarith
  have hk_pos : (0 : ℝ) < ((alg.π n).steps : ℝ) := by linarith
  have hr1_ge : ((alg.π n).steps : ℝ) ^ (-(1 / 4 : ℝ)) ≤ r1 n := by
    dsimp only [r1]
    rw [Real.rpow_neg hk_pos.le, Real.rpow_neg hqn_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hqn_pos _)
      (Real.rpow_le_rpow hqn_pos.le hk_low (by norm_num))
  have hr3_ge : ((alg.π n).steps : ℝ) ^ (-(3 / 4 : ℝ)) ≤ r3 n := by
    dsimp only [r3]
    rw [Real.rpow_neg hk_pos.le, Real.rpow_neg hqn_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hqn_pos _)
      (Real.rpow_le_rpow hqn_pos.le hk_low (by norm_num))
  let m_n := auxMeshCount (alg.π n).steps
  let π_eq := equidistantPartition hσ.pos_T m_n (auxMeshCount_pos _)
  let π_tilde := unionPartition (alg.π n) π_eq
  have hbase := herr1 alg n
  dsimp only at hbase
  have hmul_base := mul_le_mul_of_nonneg_left hbase (Real.sqrt_nonneg ((alg.π n).steps : ℝ))
  let S1 : ℝ := ∑ j ∈ range π_tilde.steps,
    ‖projL2 (M n) (σ (π_tilde.grid j))‖ * (π_tilde.grid (j + 1) - π_tilde.grid j)
  let S2 : ℝ := ∑ j ∈ range π_tilde.steps,
    ‖projL2 (M n) (σ (π_tilde.grid j))‖ ^ 2 * (π_tilde.grid (j + 1) - π_tilde.grid j) ^ 2
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun j hj ↦
    mul_nonneg (norm_nonneg _) (π_tilde.step_pos (Finset.mem_range.mp hj)).le
  have hcs : S1 ^ 2 ≤ S2 * (π_tilde.steps : ℝ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (range π_tilde.steps)
      (fun j ↦ ‖projL2 (M n) (σ (π_tilde.grid j))‖ * (π_tilde.grid (j + 1) - π_tilde.grid j))
      (fun _ ↦ (1 : ℝ))
    simpa [S1, S2, mul_pow] using h
  have hkt_pos : (0 : ℝ) < (π_tilde.steps : ℝ) := Nat.cast_pos.mpr π_tilde.pos_steps
  have hkt_le : (π_tilde.steps : ℝ) ≤ ((alg.π n).steps : ℝ) * (1 + r1 n) := by
    have h1 : π_tilde.steps ≤ (alg.π n).steps + m_n := by
      have hu := unionPartition_steps_le (alg.π n) π_eq
      have hpeq : π_eq.steps = m_n := equidistantPartition_steps _ _ _
      rw [hpeq] at hu
      exact hu.trans (Nat.sub_le _ _)
    have h2 : (π_tilde.steps : ℝ) ≤ ((alg.π n).steps : ℝ) + (m_n : ℝ) := by exact_mod_cast h1
    have h3 : (m_n : ℝ) ≤ ((alg.π n).steps : ℝ) * r1 n := by
      have hd := (auxMeshCount_div_le hk_ge4).trans hr1_ge
      linarith [(div_le_iff₀ hk_pos).mp hd]
    linarith
  have hratio_le : 1 / (1 + r1 n) ≤ ((alg.π n).steps : ℝ) / (π_tilde.steps : ℝ) := by
    have hr1_nn : 0 ≤ r1 n := by positivity
    rw [div_le_div_iff₀ (by linarith) hkt_pos]
    linarith
  have hmain_term : ratio_low n * ((1 / Real.sqrt 6) * S1) ≤
      Real.sqrt ((alg.π n).steps : ℝ) * Real.sqrt ((1 / 6 : ℝ) * S2) := by
    have hsq_in : (1 / (1 + r1 n)) * ((1 / 6 : ℝ) * S1 ^ 2) ≤
        ((alg.π n).steps : ℝ) * ((1 / 6 : ℝ) * S2) := by
      calc (1 / (1 + r1 n)) * ((1 / 6 : ℝ) * S1 ^ 2)
          ≤ (((alg.π n).steps : ℝ) / (π_tilde.steps : ℝ)) * ((1 / 6 : ℝ) * S1 ^ 2) :=
            mul_le_mul_of_nonneg_right hratio_le (by positivity)
        _ ≤ (((alg.π n).steps : ℝ) / (π_tilde.steps : ℝ)) *
              ((1 / 6 : ℝ) * (S2 * (π_tilde.steps : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by norm_num)) (by positivity)
        _ = ((alg.π n).steps : ℝ) * ((1 / 6 : ℝ) * S2) := by
            field_simp [hkt_pos.ne']
    have hlhs_eq : Real.sqrt ((1 / (1 + r1 n)) * ((1 / 6 : ℝ) * S1 ^ 2)) =
        ratio_low n * ((1 / Real.sqrt 6) * S1) := by
      have hr1_nn : 0 ≤ 1 / (1 + r1 n) := by positivity
      dsimp only [ratio_low]
      rw [Real.sqrt_mul hr1_nn, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 6),
        Real.sqrt_sq hS1_nn, Real.sqrt_div zero_le_one, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hrhs_eq : Real.sqrt (((alg.π n).steps : ℝ) * ((1 / 6 : ℝ) * S2)) =
        Real.sqrt ((alg.π n).steps : ℝ) * Real.sqrt ((1 / 6 : ℝ) * S2) :=
      Real.sqrt_mul hk_pos.le _
    rw [← hlhs_eq, ← hrhs_eq]
    exact Real.sqrt_le_sqrt hsq_in
  have hmesh_tilde : ∀ j < π_tilde.steps,
      π_tilde.grid (j + 1) - π_tilde.grid j ≤ 2 * T * r3 n := by
    intro j hj
    calc π_tilde.grid (j + 1) - π_tilde.grid j ≤ π_tilde.meshSize := π_tilde.step_le_meshSize hj
      _ ≤ π_eq.meshSize := unionPartition_meshSize_le_right (alg.π n) π_eq
      _ = T * (1 / (m_n : ℝ)) := by
          rw [equidistantPartition_meshSize hσ.pos_T m_n (auxMeshCount_pos _), div_eq_mul_one_div]
      _ ≤ T * (2 * ((alg.π n).steps : ℝ) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (inv_auxMeshCount_le hk_ge4) hσ.pos_T.le
      _ ≤ T * (2 * r3 n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr3_ge zero_le_two) hσ.pos_T.le
      _ = 2 * T * r3 n := by ring
  have hfact2 := norm_sum_projL2_sub_integral_le hσ π_tilde.grid_zero π_tilde.grid_last
    π_tilde.monotoneOn hmesh_tilde (M n)
  have hS1_ge : constNoneq T σ - rem_int n ≤ (1 / Real.sqrt 6) * S1 := by
    have hlow_S1 : I1 - C₂ * T * (2 * T * r3 n + δ (M n)) ≤ S1 := by
      linarith [(abs_sub_le_iff.mp hfact2).2]
    have hmul := mul_le_mul_of_nonneg_left hlow_S1 (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 6)
    rw [constNoneq_def]
    dsimp only [rem_int, I1] at hmul ⊢
    linarith
  have hrat_le1 : ratio_low n ≤ 1 := by
    have hr1_nn : 0 ≤ r1 n := by positivity
    calc ratio_low n = Real.sqrt (1 / (1 + r1 n)) := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (div_le_one_of_le₀ (by linarith) (by linarith))
      _ = 1 := Real.sqrt_one
  have hrat_nn : 0 ≤ ratio_low n := Real.sqrt_nonneg _
  have hrem_nn : 0 ≤ rem_int n := by
    dsimp only [rem_int]
    have : 0 ≤ r3 n := by positivity
    have : 0 ≤ δ (M n) := (hσ.decay.pos (M n)).le
    positivity [hσ.pos_C₂.le, hσ.pos_T.le]
  have hmain_ge : constNoneq T σ - ((1 - ratio_low n) * constNoneq T σ + rem_int n) ≤
      Real.sqrt ((alg.π n).steps : ℝ) * Real.sqrt ((1 / 6 : ℝ) * S2) := by
    have h1 := mul_le_mul_of_nonneg_left hS1_ge hrat_nn
    have h2 : ratio_low n * rem_int n ≤ rem_int n := mul_le_of_le_one_left hrem_nn hrat_le1
    linarith [hmain_term]
  have hpen1 : Real.sqrt ((alg.π n).steps : ℝ) * (D₁ * (m_n : ℝ)⁻¹) ≤ 2 * D₁ * r1 n := by
    calc Real.sqrt ((alg.π n).steps : ℝ) * (D₁ * (m_n : ℝ)⁻¹)
        = D₁ * (Real.sqrt ((alg.π n).steps : ℝ) / (m_n : ℝ)) := by ring
      _ ≤ D₁ * (2 * ((alg.π n).steps : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (sqrt_div_auxMeshCount_le hk_ge4) hD₁.le
      _ ≤ D₁ * (2 * r1 n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1_ge zero_le_two) hD₁.le
      _ = 2 * D₁ * r1 n := by ring
  have hpen2 : Real.sqrt ((alg.π n).steps : ℝ) * (D₂ * δ (M n)) ≤
      D₂ * Real.sqrt Cbar₁ * (Real.sqrt (n : ℝ) * δ (M n)) := by
    have hsq_le : Real.sqrt ((alg.π n).steps : ℝ) ≤ Real.sqrt Cbar₁ * Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul hCbar₁.le]
      exact Real.sqrt_le_sqrt hk_high
    calc Real.sqrt ((alg.π n).steps : ℝ) * (D₂ * δ (M n))
        = D₂ * δ (M n) * Real.sqrt ((alg.π n).steps : ℝ) := by ring
      _ ≤ D₂ * δ (M n) * (Real.sqrt Cbar₁ * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hD₂.le (hσ.decay.pos _).le)
      _ = D₂ * Real.sqrt Cbar₁ * (Real.sqrt (n : ℝ) * δ (M n)) := by ring
  rw [hM_eq] at hmul_base
  dsimp only [S2] at hmain_ge
  dsimp only [err]
  linarith

/-- Quantitative uniform lower bound in the equidistant subclass `\chi_{eq}` (`main.tex:448-458`):
depends on `alg` **only** through `(M, Cbar₁, Cbar₂)` whenever `alg.π n` is equidistant and
`Cbar₂ * √n ≤ (alg.π n).steps ≤ Cbar₁ * n`. -/
private lemma uniform_step_err_lower_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (M : ℕ → ℕ) (hM : M ∈ admissibleTruncations δ)
    {Cbar₁ Cbar₂ : ℝ} (hCbar₁ : 0 < Cbar₁) (hCbar₂ : 0 < Cbar₂) :
    ∃ err_eq : ℕ → ℝ, Tendsto err_eq atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ (alg : AdmissibleMethod W P T δ),
        alg.M = M →
        Cbar₂ * Real.sqrt (n : ℝ) ≤ ((alg.π n).steps : ℝ) →
        ((alg.π n).steps : ℝ) ≤ Cbar₁ * (n : ℝ) →
        (∀ j ≤ (alg.π n).steps, (alg.π n).grid j =
          (equidistantPartition hσ.pos_T (alg.π n).steps (alg.π n).pos_steps).grid j) →
        constEq T σ - err_eq n ≤
          Real.sqrt ((alg.π n).steps : ℝ) *
            l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) := by
  obtain ⟨K, hK_pos, hK⟩ := l2ProcessNorm_sol_sub_measurable_ge hW ha hσ x₀
  let q_min (n : ℕ) : ℝ := Cbar₂ * Real.sqrt (n : ℝ)
  have hq_top : Tendsto q_min atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.sqrt x) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max 0 b ^ 2, fun x hx ↦ ?_⟩
      calc b ≤ max 0 b := le_max_right 0 b
        _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    exact (h1.comp tendsto_natCast_atTop_atTop).const_mul_atTop hCbar₂
  have hinv_q : Tendsto (fun n ↦ (q_min n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hq_top
  have hinv_sq_q : Tendsto (fun n ↦ (Real.sqrt (q_min n))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.sqrt x) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max 0 b ^ 2, fun x hx ↦ ?_⟩
      calc b ≤ max 0 b := le_max_right 0 b
        _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    exact tendsto_inv_atTop_zero.comp (h1.comp hq_top)
  obtain ⟨_, hM_top, hM_prod⟩ := mem_admissibleTruncations_iff.mp hM
  have hδM_lim : Tendsto (fun n : ℕ ↦ δ (M n)) atTop (𝓝 0) := hσ.decay.tendsto.comp hM_top
  let rem_sq (n : ℕ) : ℝ :=
    (T / 6) * (2 * C₂ ^ 2 * (1 + T) * T * (T * (q_min n)⁻¹ + δ (M n)))
  let err_eq (n : ℕ) : ℝ :=
    Real.sqrt (rem_sq n) + Real.sqrt T * K * T * (Real.sqrt (q_min n))⁻¹ +
      Real.sqrt T * K * Real.sqrt Cbar₁ * (Real.sqrt (n : ℝ) * δ (M n))
  have herr_lim : Tendsto err_eq atTop (𝓝 0) := by
    have hrem_sq_lim : Tendsto rem_sq atTop (𝓝 0) := by
      have h := ((hinv_q.const_mul T).add hδM_lim).const_mul
        ((T / 6) * (2 * C₂ ^ 2 * (1 + T) * T))
      simpa [rem_sq, mul_assoc] using h
    have hp1 : Tendsto (fun n : ℕ ↦ Real.sqrt (rem_sq n)) atTop (𝓝 0) := by
      have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hrem_sq_lim
      rw [Real.sqrt_zero] at hsq
      exact hsq.congr fun _ ↦ rfl
    have hp2 : Tendsto (fun n : ℕ ↦ Real.sqrt T * K * T * (Real.sqrt (q_min n))⁻¹) atTop (𝓝 0) := by
      simpa using hinv_sq_q.const_mul (Real.sqrt T * K * T)
    have hp3 : Tendsto
        (fun n : ℕ ↦ Real.sqrt T * K * Real.sqrt Cbar₁ * (Real.sqrt (n : ℝ) * δ (M n)))
        atTop (𝓝 0) := by
      simpa using hM_prod.const_mul (Real.sqrt T * K * Real.sqrt Cbar₁)
    simpa [err_eq] using (hp1.add hp2).add hp3
  refine ⟨err_eq, herr_lim, ?_⟩
  filter_upwards [hq_top.eventually_ge_atTop 1] with n hqn1 alg hM_eq hk_low hk_high heq_grid
  have hqn_pos : 0 < q_min n := by linarith
  have hk_pos : (0 : ℝ) < ((alg.π n).steps : ℝ) := hqn_pos.trans_le hk_low
  have hstep_eq (j : ℕ) (hj : j < (alg.π n).steps) :
      (alg.π n).grid (j + 1) - (alg.π n).grid j = T / ((alg.π n).steps : ℝ) := by
    rw [heq_grid (j + 1) (Nat.succ_le_of_lt hj), heq_grid j hj.le,
      equidistantPartition_grid, equidistantPartition_grid]
    push_cast
    field_simp [hk_pos.ne']
    ring
  have hmesh_eq : (alg.π n).meshSize = T / ((alg.π n).steps : ℝ) := by
    apply le_antisymm
    · rw [TimePartition.meshSize_def]
      refine Finset.sup'_le _ _ fun j hj ↦ (hstep_eq j (Finset.mem_range.mp hj)).le
    · exact (hstep_eq 0 (alg.π n).pos_steps).symm.le.trans
        ((alg.π n).step_le_meshSize (alg.π n).pos_steps)
  have hbase := hK (alg.M n) (alg.π n) (alg.measurable_Φ n) (alg.memLp_eval n)
  simp_rw [← AdmissibleMethod.eval_apply] at hbase
  have hmul_base := mul_le_mul_of_nonneg_left hbase (Real.sqrt_nonneg ((alg.π n).steps : ℝ))
  let R_eq : ℝ := ∑ j ∈ range (alg.π n).steps,
    ‖projL2 (M n) (σ ((alg.π n).grid j))‖ ^ 2 * ((alg.π n).grid (j + 1) - (alg.π n).grid j)
  have hbridge_eq : Real.sqrt ((alg.π n).steps : ℝ) *
      Real.sqrt ((1 / 6 : ℝ) * ∑ j ∈ range (alg.π n).steps,
        ‖projL2 (M n) (σ ((alg.π n).grid j))‖ ^ 2 *
          ((alg.π n).grid (j + 1) - (alg.π n).grid j) ^ 2) =
      Real.sqrt ((T / 6) * R_eq) := by
    rw [← Real.sqrt_mul hk_pos.le]
    congr 1
    dsimp only [R_eq]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hdt := hstep_eq j (Finset.mem_range.mp hj)
    rw [hdt]
    field_simp [hk_pos.ne']
  have hmesh_bd : ∀ j < (alg.π n).steps,
      (alg.π n).grid (j + 1) - (alg.π n).grid j ≤ T * (q_min n)⁻¹ := by
    intro j hj
    rw [hstep_eq j hj, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hqn_pos hk_low) hσ.pos_T.le
  have hfact_sq := norm_sq_sum_projL2_sub_integral_le hσ (alg.π n).grid_zero (alg.π n).grid_last
    (alg.π n).monotoneOn hmesh_bd (M n)
  have hI2_le : (constEq T σ) ^ 2 ≤ (T / 6) * R_eq + rem_sq n := by
    have hI2_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖σ s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hσ.pos_T.le fun _ _ ↦ sq_nonneg _
    have hceq_sq : (constEq T σ) ^ 2 = (T / 6) * ∫ s in (0 : ℝ)..T, ‖σ s‖ ^ 2 := by
      rw [constEq_def, mul_pow, Real.sq_sqrt (by positivity [hσ.pos_T.le]), Real.sq_sqrt hI2_nn]
    rw [hceq_sq]
    have hlow_R : (∫ s in (0 : ℝ)..T, ‖σ s‖ ^ 2) -
        2 * C₂ ^ 2 * (1 + T) * T * (T * (q_min n)⁻¹ + δ (M n)) ≤ R_eq := by
      linarith [(abs_sub_le_iff.mp hfact_sq).2]
    have hmul := mul_le_mul_of_nonneg_left hlow_R (by positivity [hσ.pos_T.le] : 0 ≤ T / 6)
    dsimp only [rem_sq]
    linarith
  have hR_nn : 0 ≤ (T / 6) * R_eq := by
    refine mul_nonneg (by positivity [hσ.pos_T.le]) (Finset.sum_nonneg fun j hj ↦ ?_)
    exact mul_nonneg (sq_nonneg _) ((alg.π n).step_pos (Finset.mem_range.mp hj)).le
  have hrem_nn : 0 ≤ rem_sq n := by
    dsimp only [rem_sq]
    have : 0 ≤ (q_min n)⁻¹ := inv_nonneg.mpr hqn_pos.le
    have : 0 ≤ δ (M n) := (hσ.decay.pos (M n)).le
    positivity [hσ.pos_T.le, hσ.pos_C₂.le]
  have hsqrt_sub : constEq T σ - Real.sqrt (rem_sq n) ≤ Real.sqrt ((T / 6) * R_eq) := by
    have hsum_sq : (Real.sqrt ((T / 6) * R_eq) + Real.sqrt (rem_sq n)) ^ 2 ≥
        (T / 6) * R_eq + rem_sq n := by
      have hcross : 0 ≤ 2 * (Real.sqrt ((T / 6) * R_eq) * Real.sqrt (rem_sq n)) := by positivity
      calc (Real.sqrt ((T / 6) * R_eq) + Real.sqrt (rem_sq n)) ^ 2
          = (Real.sqrt ((T / 6) * R_eq)) ^ 2 + (Real.sqrt (rem_sq n)) ^ 2 +
              2 * (Real.sqrt ((T / 6) * R_eq) * Real.sqrt (rem_sq n)) := by ring
        _ = (T / 6) * R_eq + rem_sq n +
              2 * (Real.sqrt ((T / 6) * R_eq) * Real.sqrt (rem_sq n)) := by
              rw [Real.sq_sqrt hR_nn, Real.sq_sqrt hrem_nn]
        _ ≥ (T / 6) * R_eq + rem_sq n := by linarith
    have hle_sq : (constEq T σ) ^ 2 ≤
        (Real.sqrt ((T / 6) * R_eq) + Real.sqrt (rem_sq n)) ^ 2 := hI2_le.trans hsum_sq
    have hnonneg_r : 0 ≤ Real.sqrt ((T / 6) * R_eq) + Real.sqrt (rem_sq n) := by positivity
    have h1 : constEq T σ ≤ Real.sqrt ((T / 6) * R_eq) + Real.sqrt (rem_sq n) := by
      nlinarith [constEq_nonneg T σ]
    linarith
  have hpen_mesh : Real.sqrt ((alg.π n).steps : ℝ) *
      (Real.sqrt T * K * (alg.π n).meshSize) ≤
      Real.sqrt T * K * T * (Real.sqrt (q_min n))⁻¹ := by
    rw [hmesh_eq]
    have hsq_pos : 0 < Real.sqrt ((alg.π n).steps : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hid : Real.sqrt ((alg.π n).steps : ℝ) *
        (Real.sqrt T * K * (T / ((alg.π n).steps : ℝ))) =
        Real.sqrt T * K * T * (Real.sqrt ((alg.π n).steps : ℝ))⁻¹ := by
      have hsq2 : (Real.sqrt ((alg.π n).steps : ℝ)) ^ 2 = ((alg.π n).steps : ℝ) :=
        Real.sq_sqrt hk_pos.le
      nth_rw 2 [← hsq2]
      field_simp [hsq_pos.ne']
    rw [hid]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (Real.sqrt_pos.mpr hqn_pos) (Real.sqrt_le_sqrt hk_low))
      (by positivity [hσ.pos_T.le])
  have hpen_trunc : Real.sqrt ((alg.π n).steps : ℝ) * (Real.sqrt T * K * δ (M n)) ≤
      Real.sqrt T * K * Real.sqrt Cbar₁ * (Real.sqrt (n : ℝ) * δ (M n)) := by
    have hsq_le : Real.sqrt ((alg.π n).steps : ℝ) ≤ Real.sqrt Cbar₁ * Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul hCbar₁.le]
      exact Real.sqrt_le_sqrt hk_high
    calc Real.sqrt ((alg.π n).steps : ℝ) * (Real.sqrt T * K * δ (M n))
        = Real.sqrt T * K * δ (M n) * Real.sqrt ((alg.π n).steps : ℝ) := by ring
      _ ≤ Real.sqrt T * K * δ (M n) * (Real.sqrt Cbar₁ * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity [hσ.pos_T.le, (hσ.decay.pos (M n)).le])
      _ = Real.sqrt T * K * Real.sqrt Cbar₁ * (Real.sqrt (n : ℝ) * δ (M n)) := by ring
  rw [hM_eq] at hmul_base
  have hexp_pen : Real.sqrt ((alg.π n).steps : ℝ) *
      (Real.sqrt T * K * ((alg.π n).meshSize + δ (M n))) =
      Real.sqrt ((alg.π n).steps : ℝ) * (Real.sqrt T * K * (alg.π n).meshSize) +
      Real.sqrt ((alg.π n).steps : ℝ) * (Real.sqrt T * K * δ (M n)) := by ring
  dsimp only [err_eq]
  linarith [hmul_base, hbridge_eq, hsqrt_sub, hpen_mesh, hpen_trunc, hexp_pen]

/-- Equation `(18)` (`\label{eq:err_lower_est_2}`, `main.tex:435`): unconditional `liminf`-style
lower bound for every `alg ∈ \chi_{noneq}`: for every `L < constNoneq T σ` (when `σ ≢ 0`),
eventually `L < (alg.M n)^(-1/2) * (methodCost T σ alg n)^(1/2) * ‖X - alg.eval n‖₂`. -/
theorem liminf_cost_err_noneq_gt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (hσ_ne : ∃ t ∈ Icc 0 T, σ t ≠ 0) (alg : AdmissibleMethod W P T δ)
    {L : ℝ} (hL : L < constNoneq T σ) :
    ∀ᶠ n : ℕ in atTop,
      L < (Real.sqrt (alg.M n : ℝ))⁻¹ * Real.sqrt (methodCost T σ alg n) *
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) := by
  obtain ⟨Cbar₁, hCbar₁, Cbar₂, hCbar₂, n₀, hbd⟩ := alg.steps_bounds
  obtain ⟨err, herr_lim, hunif⟩ := uniform_step_err_lower_noneq hW ha hσ x₀
    alg.M alg.mem_trunc hCbar₁ hCbar₂
  have herr_small : ∀ᶠ n in atTop, err n < constNoneq T σ - L :=
    herr_lim.eventually (Iio_mem_nhds (sub_pos.mpr hL))
  have hM_pos : ∀ᶠ n in atTop, 1 ≤ alg.M n :=
    (mem_admissibleTruncations_iff.mp alg.mem_trunc).2.1.eventually_ge_atTop 1
  filter_upwards [hunif, herr_small, hM_pos, eventually_ge_atTop n₀] with n hlow herr hM1 hn₀
  have hM_real : (0 : ℝ) < (alg.M n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqM : Real.sqrt (alg.M n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_real).ne'
  rw [methodCost_of_exists_ne_zero hσ_ne, Real.sqrt_mul hM_real.le, inv_mul_cancel_left₀ hsqM]
  have hstep := hlow alg rfl (hbd n hn₀).1 (hbd n hn₀).2
  linarith

/-- Equation `(19)` (`\label{eq:proof_lower_bound_noneq}`, `main.tex:444`): for every admissible
method `alg ∈ \chi_{noneq}` and non-degenerate `σ ≢ 0`,
`M_n^(1/2) * constNoneq T σ ⪅ (methodCost T σ alg n)^(1/2) * ‖X - alg.eval n‖₂`. -/
theorem proof_lower_bound_noneq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (hσ_ne : ∃ t ∈ Icc 0 T, σ t ≠ 0) (alg : AdmissibleMethod W P T δ) :
    AsympLe (fun n ↦ Real.sqrt (alg.M n : ℝ) * constNoneq T σ)
      (fun n ↦ Real.sqrt (methodCost T σ alg n) *
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) := by
  have hc_pos : 0 < constNoneq T σ := (constNoneq_pos_iff hσ).mpr hσ_ne
  have hM_pos : ∀ᶠ n in atTop, 1 ≤ alg.M n :=
    (mem_admissibleTruncations_iff.mp alg.mem_trunc).2.1.eventually_ge_atTop 1
  have ha_pos : ∀ᶠ n in atTop, 0 < Real.sqrt (alg.M n : ℝ) * constNoneq T σ := by
    filter_upwards [hM_pos] with n hn
    have : (0 : ℝ) < (alg.M n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hhalf := liminf_cost_err_noneq_gt hW ha hσ x₀ hσ_ne alg
    (show constNoneq T σ / 2 < constNoneq T σ by linarith)
  have hb_pos : ∀ᶠ n in atTop, 0 < Real.sqrt (methodCost T σ alg n) *
      l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) := by
    filter_upwards [hM_pos, hhalf] with n hn hgt
    have hM_real : (0 : ℝ) < (alg.M n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := mul_lt_mul_of_pos_left hgt (Real.sqrt_pos.mpr hM_real)
    have hsqM : Real.sqrt (alg.M n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_real).ne'
    have hcancel : Real.sqrt (alg.M n : ℝ) *
        ((Real.sqrt (alg.M n : ℝ))⁻¹ * Real.sqrt (methodCost T σ alg n) *
          l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) =
        Real.sqrt (methodCost T σ alg n) *
          l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) := by
      field_simp [hsqM]
    rw [hcancel] at hmul
    exact (mul_pos (Real.sqrt_pos.mpr hM_real) (half_pos hc_pos)).trans hmul
  refine asympLe_of_forall_lt_one_eventually_lt_div ha_pos hb_pos fun r hr ↦ ?_
  have hr_lim := liminf_cost_err_noneq_gt hW ha hσ x₀ hσ_ne alg
    (show r * constNoneq T σ < constNoneq T σ by nlinarith)
  filter_upwards [hM_pos, hr_lim] with n hn hgt
  have hM_real : (0 : ℝ) < (alg.M n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqM_pos : 0 < Real.sqrt (alg.M n : ℝ) := Real.sqrt_pos.mpr hM_real
  rw [lt_div_iff₀ (mul_pos hsqM_pos hc_pos)]
  have hmul := mul_lt_mul_of_pos_left hgt hsqM_pos
  have hcancel : Real.sqrt (alg.M n : ℝ) *
      ((Real.sqrt (alg.M n : ℝ))⁻¹ * Real.sqrt (methodCost T σ alg n) *
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) =
      Real.sqrt (methodCost T σ alg n) *
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) := by
    field_simp [hsqM_pos.ne']
  rw [hcancel] at hmul
  linarith

/-- Equation `\label{eq:err_lower_est_3}` (`main.tex:450`): `liminf` lower bound for every
equidistant method `alg ∈ \chi_{eq}`. -/
theorem liminf_cost_err_eq_gt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (hσ_ne : ∃ t ∈ Icc 0 T, σ t ≠ 0) (alg : AdmissibleMethod W P T δ)
    (heq : alg.IsEquidistant hσ.pos_T) {L : ℝ} (hL : L < constEq T σ) :
    ∀ᶠ n : ℕ in atTop,
      L < (Real.sqrt (alg.M n : ℝ))⁻¹ * Real.sqrt (methodCost T σ alg n) *
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) := by
  obtain ⟨Cbar₁, hCbar₁, Cbar₂, hCbar₂, n₀, hbd⟩ := alg.steps_bounds
  obtain ⟨n₁, hn₁_eq⟩ := AdmissibleMethod.isEquidistant_iff hσ.pos_T alg |>.mp heq
  obtain ⟨err_eq, herr_lim, hunif⟩ := uniform_step_err_lower_eq hW ha hσ x₀
    alg.M alg.mem_trunc hCbar₁ hCbar₂
  have herr_small : ∀ᶠ n in atTop, err_eq n < constEq T σ - L :=
    herr_lim.eventually (Iio_mem_nhds (sub_pos.mpr hL))
  have hM_pos : ∀ᶠ n in atTop, 1 ≤ alg.M n :=
    (mem_admissibleTruncations_iff.mp alg.mem_trunc).2.1.eventually_ge_atTop 1
  filter_upwards [hunif, herr_small, hM_pos, eventually_ge_atTop (max n₀ n₁)]
    with n hlow herr hM1 hn_max
  have hM_real : (0 : ℝ) < (alg.M n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqM : Real.sqrt (alg.M n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_real).ne'
  rw [methodCost_of_exists_ne_zero hσ_ne, Real.sqrt_mul hM_real.le, inv_mul_cancel_left₀ hsqM]
  have hn₀ : n₀ ≤ n := (le_max_left n₀ n₁).trans hn_max
  have hn₁ : n₁ ≤ n := (le_max_right n₀ n₁).trans hn_max
  have hstep := hlow alg rfl (hbd n hn₀).1 (hbd n hn₀).2 (hn₁_eq n hn₁)
  linarith

/-- Equation `(21)` / `\label{eq:proof_lower_bound_eq}` (`main.tex:457`): for every equidistant
admissible method `alg ∈ \chi_{eq}` and non-degenerate `σ ≢ 0`,
`M_n^(1/2) * constEq T σ ⪅ (methodCost T σ alg n)^(1/2) * ‖X - alg.eval n‖₂`. -/
theorem proof_lower_bound_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (hσ_ne : ∃ t ∈ Icc 0 T, σ t ≠ 0) (alg : AdmissibleMethod W P T δ)
    (heq : alg.IsEquidistant hσ.pos_T) :
    AsympLe (fun n ↦ Real.sqrt (alg.M n : ℝ) * constEq T σ)
      (fun n ↦ Real.sqrt (methodCost T σ alg n) *
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) := by
  have hc_pos : 0 < constEq T σ := (constEq_pos_iff hσ).mpr hσ_ne
  have hM_pos : ∀ᶠ n in atTop, 1 ≤ alg.M n :=
    (mem_admissibleTruncations_iff.mp alg.mem_trunc).2.1.eventually_ge_atTop 1
  have ha_pos : ∀ᶠ n in atTop, 0 < Real.sqrt (alg.M n : ℝ) * constEq T σ := by
    filter_upwards [hM_pos] with n hn
    have : (0 : ℝ) < (alg.M n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hhalf := liminf_cost_err_eq_gt hW ha hσ x₀ hσ_ne alg heq
    (show constEq T σ / 2 < constEq T σ by linarith)
  have hb_pos : ∀ᶠ n in atTop, 0 < Real.sqrt (methodCost T σ alg n) *
      l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) := by
    filter_upwards [hM_pos, hhalf] with n hn hgt
    have hM_real : (0 : ℝ) < (alg.M n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := mul_lt_mul_of_pos_left hgt (Real.sqrt_pos.mpr hM_real)
    have hsqM : Real.sqrt (alg.M n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_real).ne'
    have hcancel : Real.sqrt (alg.M n : ℝ) *
        ((Real.sqrt (alg.M n : ℝ))⁻¹ * Real.sqrt (methodCost T σ alg n) *
          l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) =
        Real.sqrt (methodCost T σ alg n) *
          l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) := by
      field_simp [hsqM]
    rw [hcancel] at hmul
    exact (mul_pos (Real.sqrt_pos.mpr hM_real) (half_pos hc_pos)).trans hmul
  refine asympLe_of_forall_lt_one_eventually_lt_div ha_pos hb_pos fun r hr ↦ ?_
  have hr_lim := liminf_cost_err_eq_gt hW ha hσ x₀ hσ_ne alg heq
    (show r * constEq T σ < constEq T σ by nlinarith)
  filter_upwards [hM_pos, hr_lim] with n hn hgt
  have hM_real : (0 : ℝ) < (alg.M n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqM_pos : 0 < Real.sqrt (alg.M n : ℝ) := Real.sqrt_pos.mpr hM_real
  rw [lt_div_iff₀ (mul_pos hsqM_pos hc_pos)]
  have hmul := mul_lt_mul_of_pos_left hgt hsqM_pos
  have hcancel : Real.sqrt (alg.M n : ℝ) *
      ((Real.sqrt (alg.M n : ℝ))⁻¹ * Real.sqrt (methodCost T σ alg n) *
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) =
      Real.sqrt (methodCost T σ alg n) *
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) := by
    field_simp [hsqM_pos.ne']
  rw [hcancel] at hmul
  linarith

/-- **Theorem 2 (`\label{th:AC_lower}`, `\label{th:AC_noneq}` — sharp uniform-parameter infimum
form)**: over any nonempty subclass `S` of admissible methods with fixed truncation sequence
`M ∈ admissibleTruncations δ` and uniform step-window constants `(Cbar₁, Cbar₂, n₀)`, the pointwise
infimum `⨅ alg ∈ S, (methodCost ...)^(1/2) * ‖X - alg.eval n‖₂` satisfies `(20)`. -/
theorem th_AC_noneq_uniform_inf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (hσ_ne : ∃ t ∈ Icc 0 T, σ t ≠ 0) (M : ℕ → ℕ) (hM : M ∈ admissibleTruncations δ)
    {Cbar₁ Cbar₂ : ℝ} (hCbar₁ : 0 < Cbar₁) (hCbar₂ : 0 < Cbar₂) (n₀ : ℕ)
    {S : Set (AdmissibleMethod W P T δ)} (hS_ne : S.Nonempty)
    (hS_unif : ∀ alg ∈ S, alg.M = M ∧ ∀ n ≥ n₀,
      Cbar₂ * Real.sqrt (n : ℝ) ≤ ((alg.π n).steps : ℝ) ∧
        ((alg.π n).steps : ℝ) ≤ Cbar₁ * (n : ℝ)) :
    AsympLe (fun n ↦ Real.sqrt (M n : ℝ) * constNoneq T σ)
      (fun n ↦ sInf ((fun alg : AdmissibleMethod W P T δ ↦
        Real.sqrt (methodCost T σ alg n) *
          l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) '' S)) := by
  have hc_pos : 0 < constNoneq T σ := (constNoneq_pos_iff hσ).mpr hσ_ne
  obtain ⟨err, herr_lim, hunif⟩ := uniform_step_err_lower_noneq hW ha hσ x₀ M hM hCbar₁ hCbar₂
  have hM_pos : ∀ᶠ n in atTop, 1 ≤ M n :=
    (mem_admissibleTruncations_iff.mp hM).2.1.eventually_ge_atTop 1
  have ha_pos : ∀ᶠ n in atTop, 0 < Real.sqrt (M n : ℝ) * constNoneq T σ := by
    filter_upwards [hM_pos] with n hn
    have : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hlow_ev : ∀ r : ℝ, r < 1 → ∀ᶠ n in atTop,
      r * (Real.sqrt (M n : ℝ) * constNoneq T σ) <
        sInf ((fun alg : AdmissibleMethod W P T δ ↦
          Real.sqrt (methodCost T σ alg n) *
            l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) '' S) := by
    intro r hr
    let mid : ℝ := (1 + r) / 2
    have hmid_lt : mid < 1 := by dsimp [mid]; linarith
    have hr_lt_mid : r < mid := by dsimp [mid]; linarith
    have herr_small : ∀ᶠ n in atTop, err n ≤ (1 - mid) * constNoneq T σ :=
      (herr_lim.eventually (Iio_mem_nhds (by nlinarith))).mono fun _ h ↦ h.le
    filter_upwards [hunif, herr_small, hM_pos, eventually_ge_atTop n₀]
      with n hstep herr hM1 hn₀
    have hM_real : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqM_pos : 0 < Real.sqrt (M n : ℝ) := Real.sqrt_pos.mpr hM_real
    have hinf_ge : mid * (Real.sqrt (M n : ℝ) * constNoneq T σ) ≤
        sInf ((fun alg : AdmissibleMethod W P T δ ↦
          Real.sqrt (methodCost T σ alg n) *
            l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) '' S) := by
      refine le_csInf (hS_ne.image _) ?_
      rintro _ ⟨alg, halg, rfl⟩
      dsimp only
      obtain ⟨hM_eq, hbd⟩ := hS_unif alg halg
      have h1 := hstep alg hM_eq (hbd n hn₀).1 (hbd n hn₀).2
      rw [methodCost_of_exists_ne_zero hσ_ne, hM_eq, Real.sqrt_mul hM_real.le, mul_assoc]
      have h2 : mid * constNoneq T σ ≤ constNoneq T σ - err n := by linarith
      calc mid * (Real.sqrt (M n : ℝ) * constNoneq T σ)
          = Real.sqrt (M n : ℝ) * (mid * constNoneq T σ) := by ring
        _ ≤ Real.sqrt (M n : ℝ) * (constNoneq T σ - err n) :=
            mul_le_mul_of_nonneg_left h2 hsqM_pos.le
        _ ≤ Real.sqrt (M n : ℝ) * (Real.sqrt ((alg.π n).steps : ℝ) *
              l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) :=
            mul_le_mul_of_nonneg_left h1 hsqM_pos.le
    exact (mul_lt_mul_of_pos_right hr_lt_mid (mul_pos hsqM_pos hc_pos)).trans_le hinf_ge
  have hb_pos : ∀ᶠ n in atTop, 0 < sInf ((fun alg : AdmissibleMethod W P T δ ↦
      Real.sqrt (methodCost T σ alg n) *
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) '' S) := by
    filter_upwards [ha_pos, hlow_ev (1 / 2) (by norm_num)] with n ha hgt
    exact (mul_pos (by norm_num) ha).trans hgt
  refine asympLe_of_forall_lt_one_eventually_lt_div ha_pos hb_pos fun r hr ↦ ?_
  filter_upwards [ha_pos, hlow_ev r hr] with n ha hgt
  exact (lt_div_iff₀ ha).mpr hgt

/-- **Theorem 2 (`\label{th:AC_lower}`, `\label{th:AC_eq}` — sharp uniform-parameter infimum
form)**: over any nonempty subclass `S` of equidistant admissible methods with fixed truncation
sequence `M ∈ admissibleTruncations δ` and uniform thresholds `(Cbar₁, Cbar₂, n₀, n₁)`, the
pointwise infimum satisfies `(21)`. -/
theorem th_AC_eq_uniform_inf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (hσ_ne : ∃ t ∈ Icc 0 T, σ t ≠ 0) (M : ℕ → ℕ) (hM : M ∈ admissibleTruncations δ)
    {Cbar₁ Cbar₂ : ℝ} (hCbar₁ : 0 < Cbar₁) (hCbar₂ : 0 < Cbar₂) (n₀ n₁ : ℕ)
    {S : Set (AdmissibleMethod W P T δ)} (hS_ne : S.Nonempty)
    (hS_unif : ∀ alg ∈ S, alg.M = M ∧
      (∀ n ≥ n₀, Cbar₂ * Real.sqrt (n : ℝ) ≤ ((alg.π n).steps : ℝ) ∧
        ((alg.π n).steps : ℝ) ≤ Cbar₁ * (n : ℝ)) ∧
      (∀ n ≥ n₁, ∀ j ≤ (alg.π n).steps,
        (alg.π n).grid j =
          (equidistantPartition hσ.pos_T (alg.π n).steps (alg.π n).pos_steps).grid j)) :
    AsympLe (fun n ↦ Real.sqrt (M n : ℝ) * constEq T σ)
      (fun n ↦ sInf ((fun alg : AdmissibleMethod W P T δ ↦
        Real.sqrt (methodCost T σ alg n) *
          l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) '' S)) := by
  have hc_pos : 0 < constEq T σ := (constEq_pos_iff hσ).mpr hσ_ne
  obtain ⟨err_eq, herr_lim, hunif⟩ := uniform_step_err_lower_eq hW ha hσ x₀ M hM hCbar₁ hCbar₂
  have hM_pos : ∀ᶠ n in atTop, 1 ≤ M n :=
    (mem_admissibleTruncations_iff.mp hM).2.1.eventually_ge_atTop 1
  have ha_pos : ∀ᶠ n in atTop, 0 < Real.sqrt (M n : ℝ) * constEq T σ := by
    filter_upwards [hM_pos] with n hn
    have : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hlow_ev : ∀ r : ℝ, r < 1 → ∀ᶠ n in atTop,
      r * (Real.sqrt (M n : ℝ) * constEq T σ) <
        sInf ((fun alg : AdmissibleMethod W P T δ ↦
          Real.sqrt (methodCost T σ alg n) *
            l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) '' S) := by
    intro r hr
    let mid : ℝ := (1 + r) / 2
    have hr_lt_mid : r < mid := by dsimp [mid]; linarith
    have hmid_lt : mid < 1 := by dsimp [mid]; linarith
    have herr_small : ∀ᶠ n in atTop, err_eq n ≤ (1 - mid) * constEq T σ :=
      (herr_lim.eventually (Iio_mem_nhds (by nlinarith))).mono fun _ h ↦ h.le
    filter_upwards [hunif, herr_small, hM_pos, eventually_ge_atTop (max n₀ n₁)]
      with n hstep herr hM1 hn_max
    have hM_real : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqM_pos : 0 < Real.sqrt (M n : ℝ) := Real.sqrt_pos.mpr hM_real
    have hn₀ : n₀ ≤ n := (le_max_left n₀ n₁).trans hn_max
    have hn₁ : n₁ ≤ n := (le_max_right n₀ n₁).trans hn_max
    have hinf_ge : mid * (Real.sqrt (M n : ℝ) * constEq T σ) ≤
        sInf ((fun alg : AdmissibleMethod W P T δ ↦
          Real.sqrt (methodCost T σ alg n) *
            l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) '' S) := by
      refine le_csInf (hS_ne.image _) ?_
      rintro _ ⟨alg, halg, rfl⟩
      dsimp only
      obtain ⟨hM_eq, hbd, heq_g⟩ := hS_unif alg halg
      have h1 := hstep alg hM_eq (hbd n hn₀).1 (hbd n hn₀).2 (heq_g n hn₁)
      rw [methodCost_of_exists_ne_zero hσ_ne, hM_eq, Real.sqrt_mul hM_real.le, mul_assoc]
      have h2 : mid * constEq T σ ≤ constEq T σ - err_eq n := by linarith
      calc mid * (Real.sqrt (M n : ℝ) * constEq T σ)
          = Real.sqrt (M n : ℝ) * (mid * constEq T σ) := by ring
        _ ≤ Real.sqrt (M n : ℝ) * (constEq T σ - err_eq n) :=
            mul_le_mul_of_nonneg_left h2 hsqM_pos.le
        _ ≤ Real.sqrt (M n : ℝ) * (Real.sqrt ((alg.π n).steps : ℝ) *
              l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) :=
            mul_le_mul_of_nonneg_left h1 hsqM_pos.le
    exact (mul_lt_mul_of_pos_right hr_lt_mid (mul_pos hsqM_pos hc_pos)).trans_le hinf_ge
  have hb_pos : ∀ᶠ n in atTop, 0 < sInf ((fun alg : AdmissibleMethod W P T δ ↦
      Real.sqrt (methodCost T σ alg n) *
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) '' S) := by
    filter_upwards [ha_pos, hlow_ev (1 / 2) (by norm_num)] with n ha hgt
    exact (mul_pos (by norm_num) ha).trans hgt
  refine asympLe_of_forall_lt_one_eventually_lt_div ha_pos hb_pos fun r hr ↦ ?_
  filter_upwards [ha_pos, hlow_ev r hr] with n ha hgt
  exact (lt_div_iff₀ ha).mpr hgt

end Theorem2

end Papers.arxiv_2303_13171
