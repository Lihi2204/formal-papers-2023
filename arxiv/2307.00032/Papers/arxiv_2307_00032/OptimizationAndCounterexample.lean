module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samarth Gupta, Saurabh Amin, "Uncertainty
   Informed Optimal Resource Allocation with Gaussian Process based Bayesian Inference",
   arXiv:2307.00032 (v1), https://arxiv.org/abs/2307.00032. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_00032.VaccineAllocationDefs
public import Papers.arxiv_2307_00032.ScenarioReduction

/-!
# SEIRM Counterexamples, Scenario Decomposability, and Algorithm 1 Soundness

Formalization of SEIRM feasibility counterexamples (`opt_vacc_alloc.tex` Theorem 5.2), scenario
decomposability, epigraph separability, augmentation, and VSS (`opt_vacc_alloc.tex` Lemma 5.3,
`exp_results.tex` §6, `supplement_icml.tex` §4), and Algorithm 1 / elitist GA soundness
(`opt_vacc_alloc.tex` Alg. 1, `supplement_icml.tex` §11) from `arXiv:2307.00032v1`.

## Main declarations

- `negativityInit`, `negativityPolicy`, `negativitySol`, `negativitySol_isSEIRMSolOn`,
  `seirm_negativity_violation_counterexample`
- `blowupPulseW`, `blowupPolicy`, `blowupInit`, `blowupParam`,
  `seirm_finite_time_blowup_counterexample`
- `seirm_scenario_constraints_eq_pi`, `seirm_scenario_constraint_independent`,
  `seirm_scenario_constraint_update`, `exists_joint_seirm_sol_iff_forall`,
  `stochastic_epigraph_min_eq_weighted_sum`, `stochasticPeakObjective_augmented_eq_avg`,
  `vss_nonneg`, `stochastic_opt_le_noVaccine`
- `algo1EvalBatch`, `seirmEvalBatch`, `pickBetterFeasible`, `algo1SelectBatch`, `algo1Batch`,
  `algo1Run`, `algo1Run_obj_antitone`, `algo1Run_returns_some_of_exists_feasible`,
  `algo1Run_obj_le_all_seen`, `debRankLE`, `elitistCombine`,
  `elitistCombine_preserves_best_feasible`, `elitistGAUpdate`, `elitistGA_algo1Run_sound`,
  `algo1Run_seirm_nonvacuous_witness`

## Source correspondence

- `opt_vacc_alloc.tex`, Section 5 (`sec:vacc_allocation`):
  - Theorem 5.2 (`th:feasibiltiy`, lines 131–136):
    `seirm_negativity_violation_counterexample`, `seirm_finite_time_blowup_counterexample`.
  - Lemma 5.3 (`lemma:decomposability`, lines 139–144) and `eq:stoc_obj`:
    `seirm_scenario_constraints_eq_pi`, `seirm_scenario_constraint_independent`,
    `seirm_scenario_constraint_update`, `exists_joint_seirm_sol_iff_forall`,
    `stochastic_epigraph_min_eq_weighted_sum`.
  - Algorithm 1 (`algo:1`, lines 182–203): `algo1EvalBatch`, `seirmEvalBatch`,
    `algo1SelectBatch`, `algo1Batch`, `algo1Run`, `algo1Run_obj_antitone`,
    `algo1Run_returns_some_of_exists_feasible`, `algo1Run_obj_le_all_seen`,
    `algo1Run_seirm_nonvacuous_witness`.
- `exp_results.tex`, Section 6 (lines 6–12): `vss_nonneg`, `stochastic_opt_le_noVaccine`.
- `supplement_icml.tex`, Section 4 (`supp_sec:augmentation_scenarios`) and Section 11
  (lines 370–387): `stochasticPeakObjective_augmented_eq_avg`, `debRankLE`, `elitistCombine`,
  `elitistCombine_preserves_best_feasible`, `elitistGAUpdate`, `elitistGA_algo1Run_sound`.

## Formalization notes

- **Unrestricted ODE existence and nonnegativity claim (`arXiv:2307.00032v1`,
  `opt_vacc_alloc.tex:131-136`, Theorem 5.2)**: Nonnegativity and boundedness of $V_k(t)$ alone do
  not keep SEIRM trajectories nonnegative (`seirm_negativity_violation_counterexample`) or globally
  defined on $[0, T]$ (`seirm_finite_time_blowup_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2307_00032

open Function Real Set
open scoped NNReal Topology

section PrivateAnalysisHelpers

private lemma bound_le_of_nonneg_deriv {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg_c : ContinuousOn g (Icc a b))
    (hg_d : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt g d t ∧ 0 ≤ d) : g a ≤ g b := by
  let f' : ℝ → ℝ := fun t ↦ if ht : t ∈ Ioo a b then (hg_d t ht).choose else 0
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_c (f' := f')
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab <;>
    · rw [interior_Icc] at ht; dsimp only [f']; split_ifs with h
      · first | exact (hg_d t h).choose_spec.1.hasDerivWithinAt | exact (hg_d t h).choose_spec.2
      · exact absurd ht h

private lemma bound_le_of_nonpos_deriv {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg_c : ContinuousOn g (Icc a b)) (hg_d : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt g d t ∧ d ≤ 0) :
    g b ≤ g a := by
  simpa using bound_le_of_nonneg_deriv hab hg_c.neg fun t ht ↦
    let ⟨d, hd, hd0⟩ := hg_d t ht; ⟨-d, hd.neg, neg_nonneg.mpr hd0⟩

private lemma bound_le_of_deriv_ge {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_c : ContinuousOn f (Icc a b)) (hf_d : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt f d t ∧ c ≤ d) :
    f a + c * (b - a) ≤ f b := by
  have h := bound_le_of_nonneg_deriv hab (g := fun t ↦ f t - c * t)
    (hf_c.sub (continuousOn_const.mul continuousOn_id)) fun t ht ↦
      let ⟨d, hd, hle⟩ := hf_d t ht; ⟨_, hd.fun_sub ((hasDerivAt_id' t).const_mul c), by linarith⟩
  change f a - c * a ≤ f b - c * b at h; linarith

private lemma bound_le_of_deriv_le {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_c : ContinuousOn f (Icc a b)) (hf_d : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt f d t ∧ d ≤ c) :
    f b ≤ f a + c * (b - a) := by
  have h := bound_le_of_deriv_ge (c := -c) hab hf_c.neg fun t ht ↦
    let ⟨d, hd, hle⟩ := hf_d t ht; ⟨-d, hd.neg, by linarith⟩
  change -f a + -c * (b - a) ≤ -f b at h; linarith

private lemma left_limit_le_func_of_Ico {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfg : ∀ t ∈ Ico a b, f t ≤ g t) : f b ≤ g b := by
  have hne : (𝓝[Ioo a b] b).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]; exact right_mem_Icc.mpr hab.le
  have hm := nhdsWithin_mono b (Ioo_subset_Icc_self (a := a) (b := b))
  exact le_of_tendsto_of_tendsto ((hf.continuousWithinAt (right_mem_Icc.mpr hab.le)).mono_left hm)
    ((hg.continuousWithinAt (right_mem_Icc.mpr hab.le)).mono_left hm)
    (eventually_mem_nhdsWithin.mono fun t ht ↦ hfg t ⟨ht.1.le, ht.2⟩)

private lemma left_limit_Icc_le {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfg : ∀ t ∈ Ico a b, f t ≤ g t) : ∀ t ∈ Icc a b, f t ≤ g t := fun t ht ↦
  (eq_or_lt_of_le ht.2).elim (fun h ↦ h ▸ left_limit_le_func_of_Ico hab hf hg hfg)
    (fun h ↦ hfg t ⟨ht.1, h⟩)

private lemma nonpos_deriv_of_nonneg_left {a b c : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hd : HasDerivAt h c b) (hb : h b = 0) (hh : ∀ t ∈ Ico a b, 0 ≤ h t) : c ≤ 0 := by
  have hev : ∀ᶠ t in 𝓝[<] b, slope h b t ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    rw [slope_def_field, hb, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hh t ⟨ht.1.le, ht.2⟩) (sub_neg.mpr ht.2).le
  exact le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono b fun _ ht ↦ ne_of_lt ht)) hev

private lemma eventually_lt_within_Icc {a b t : ℝ} (ht : t ∈ Icc a b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) (hfg : f t < g t) :
    ∀ᶠ s in 𝓝[Icc a b] t, f s < g s :=
  ((hg.continuousWithinAt ht).sub (hf.continuousWithinAt ht)).eventually
    (Ioi_mem_nhds (sub_pos.mpr hfg)) |>.mono fun _ hs ↦ sub_pos.mp hs

private lemma exists_radius_of_eventually_Icc {a b t : ℝ} {P : ℝ → Prop}
    (h : ∀ᶠ s in 𝓝[Icc a b] t, P s) : ∃ r > 0, ∀ s ∈ Icc a b, |s - t| < r → P s := by
  change {s | P s} ∈ 𝓝[Icc a b] t at h; rw [Metric.mem_nhdsWithin_iff] at h
  obtain ⟨r, hr, hsub⟩ := h
  exact ⟨r, hr, fun s hs hdist ↦ hsub ⟨by rwa [Metric.mem_ball, Real.dist_eq], hs⟩⟩

private lemma forall_Icc_of_first_exit {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (hP_open : ∀ t ∈ Icc a b, P t → ∀ᶠ s in 𝓝[Icc a b] t, P s) (hPa : P a)
    (hstep : ∀ t₁ ∈ Ioc a b, (∀ t ∈ Ico a t₁, P t) → P t₁) : ∀ t ∈ Icc a b, P t := by
  by_contra hnot; push Not at hnot
  let U : Set ℝ := {t ∈ Icc a b | ¬ P t}; have hU_ne : U.Nonempty := hnot
  have hU_bdd : BddBelow U := ⟨a, fun _ ht ↦ ht.1.1⟩; let t₁ : ℝ := sInf U
  have ht₁_le : t₁ ≤ b := (csInf_le hU_bdd hU_ne.some_mem).trans hU_ne.some_mem.1.2
  have hpush {u : ℝ} (hu : u ∈ Icc a b) (hPu : P u) (hle : ∀ s ∈ U, u ≤ s) :
      ∃ r > 0, u + r / 2 ≤ t₁ := by
    obtain ⟨r, hr, hr_sub⟩ := exists_radius_of_eventually_Icc (hP_open u hu hPu)
    refine ⟨r, hr, le_csInf hU_ne fun s hs ↦ ?_⟩; by_contra hslt
    exact hs.2 (hr_sub s hs.1 (by rw [abs_of_nonneg (sub_nonneg.mpr (hle s hs))]; linarith))
  obtain ⟨ε, hε, hε_le⟩ := hpush (left_mem_Icc.mpr hab.le) hPa fun _ ht ↦ ht.1.1
  have ht₁_gt : a < t₁ := lt_of_lt_of_le (lt_add_of_pos_right a (half_pos hε)) hε_le
  have hPt₁ : P t₁ := hstep t₁ ⟨ht₁_gt, ht₁_le⟩ fun t ht ↦ by
    by_contra hnt
    exact absurd (csInf_le hU_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_le⟩, hnt⟩) (not_le_of_gt ht.2)
  obtain ⟨r, hr, hr_le⟩ := hpush ⟨le_csInf hU_ne fun _ ht ↦ ht.1.1, ht₁_le⟩ hPt₁
    fun _ hs ↦ csInf_le hU_bdd hs
  linarith

private lemma seirm_onePop_coord_sol {c₁ c₂ : Fin 1 → ℝ} {η : ℝ} {θ : SEIRParam}
    {V : VaccinePolicy 1} {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 1 × Fin 5)}
    {x : ℝ → EuclideanSpace ℝ (Fin 1 × Fin 5)}
    (hx : IsSEIRMSolOn (fun _ ↦ 1) (fun _ _ ↦ 1) c₁ c₂ η θ V T x₀ x) :
    ContinuousOn (fun t ↦ x t (0, 0)) (Icc 0 T) ∧ ContinuousOn (fun t ↦ x t (0, 1)) (Icc 0 T) ∧
      ContinuousOn (fun t ↦ x t (0, 2)) (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ x s (0, 0)) (-η * V 0 t -
        (onsetSigmoid (c₁ 0) (c₂ 0) t * θ.α) * (x t (0, 0) - η * V 0 t) * x t (0, 2)) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ x s (0, 1)) ((onsetSigmoid (c₁ 0) (c₂ 0) t * θ.α) *
        (x t (0, 0) - η * V 0 t) * x t (0, 2) - θ.β * x t (0, 1)) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ x s (0, 2)) (θ.β * x t (0, 1) - θ.γ * x t (0, 2)) t) := by
  have hsol := isSEIRMSolOn_iff.mp hx
  have hc (c : Fin 5) : ContinuousOn (fun t ↦ x t (0, c)) (Icc 0 T) :=
    (EuclideanSpace.proj ((0 : Fin 1), c)).continuous.comp_continuousOn hsol.1
  have hd (c : Fin 5) {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt (fun s ↦ x s (0, c))
      (seirmField (fun _ ↦ 1) (fun _ _ ↦ 1) c₁ c₂ η θ V t (x t) (0, c)) t := by
    change HasDerivAt (EuclideanSpace.proj ((0 : Fin 1), c) ∘ x) _ t
    exact (EuclideanSpace.proj ((0 : Fin 1), c)).hasFDerivAt.comp_hasDerivAt t (hsol.2.2.2 t ht)
  exact ⟨hc 0, hc 1, hc 2, fun t ht ↦ by simpa [seirmField_apply_S] using hd 0 ht,
    fun t ht ↦ by simpa [seirmField_apply_E] using hd 1 ht,
    fun t ht ↦ by simpa [seirmField_apply_I] using hd 2 ht⟩

end PrivateAnalysisHelpers

/-! ## Counterexamples to Unrestricted ODE Feasibility -/

section NegativityCounterexample

/-- Disease-free initial state `(S = 1, E = 0, I = 0, R = 0, M = 0)` on `Fin 1 × Fin 5`. -/
def negativityInit : EuclideanSpace ℝ (Fin 1 × Fin 5) :=
  WithLp.toLp 2 fun p : Fin 1 × Fin 5 ↦ if p.2 = 0 then (1 : ℝ) else 0
theorem negativityInit_def : negativityInit =
    WithLp.toLp 2 (fun p : Fin 1 × Fin 5 ↦ if p.2 = 0 then (1 : ℝ) else 0) := rfl
@[simp, grind =] theorem negativityInit_apply (p : Fin 1 × Fin 5) :
    negativityInit p = if p.2 = 0 then (1 : ℝ) else 0 := rfl

/-- Constant budget-feasible vaccination policy `V 0 t = 2` driving susceptible counts negative. -/
def negativityPolicy : VaccinePolicy 1 := fun _ _ ↦ 2
theorem negativityPolicy_def : negativityPolicy = fun _ _ ↦ (2 : ℝ) := rfl
@[simp, grind =] theorem negativityPolicy_apply (k : Fin 1) (t : ℝ) :
    negativityPolicy k t = 2 := rfl

/-- Closed-form SEIRM trajectory `S(t) = 1 - (99/50)*t, E = I = R = 0, M(t) = (99/50)*t`. -/
noncomputable def negativitySol (t : ℝ) : EuclideanSpace ℝ (Fin 1 × Fin 5) :=
  WithLp.toLp 2 fun p : Fin 1 × Fin 5 ↦
    match p.2 with | ⟨0, _⟩ => 1 - (99 / 50 : ℝ) * t | ⟨4, _⟩ => (99 / 50 : ℝ) * t | _ => 0
theorem negativitySol_def (t : ℝ) : negativitySol t = WithLp.toLp 2 (fun p : Fin 1 × Fin 5 ↦
    match p.2 with | ⟨0, _⟩ => 1 - (99 / 50 : ℝ) * t | ⟨4, _⟩ => (99 / 50 : ℝ) * t | _ => 0) := rfl
@[simp, grind =] theorem negativitySol_apply_S (t : ℝ) :
    negativitySol t (0, 0) = 1 - (99 / 50 : ℝ) * t := rfl
@[simp, grind =] theorem negativitySol_apply_E (t : ℝ) : negativitySol t (0, 1) = 0 := rfl
@[simp, grind =] theorem negativitySol_apply_I (t : ℝ) : negativitySol t (0, 2) = 0 := rfl
@[simp, grind =] theorem negativitySol_apply_R (t : ℝ) : negativitySol t (0, 3) = 0 := rfl
@[simp, grind =] theorem negativitySol_apply_M (t : ℝ) :
    negativitySol t (0, 4) = (99 / 50 : ℝ) * t := rfl

/-- `negativitySol` is an exact SEIRM solution on `[0, 1]` under `negativityPolicy`. -/
theorem negativitySol_isSEIRMSolOn :
    IsSEIRMSolOn (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 6 / 10) (fun _ ↦ 0) (99 / 100)
      trueSEIRParam negativityPolicy 1 negativityInit negativitySol := by
  let e₀ : EuclideanSpace ℝ (Fin 1 × Fin 5) := WithLp.toLp 2 (Pi.single (0, 0) 1)
  let e₄ : EuclideanSpace ℝ (Fin 1 × Fin 5) := WithLp.toLp 2 (Pi.single (0, 4) 1)
  have hsol_eq : negativitySol =
      fun t : ℝ ↦ (1 - (99 / 50 : ℝ) * t) • e₀ + ((99 / 50 : ℝ) * t) • e₄ := by
    ext t ⟨k, c⟩; fin_cases k; fin_cases c <;> simp [e₀, e₄]
  have hderiv (t : ℝ) : HasDerivAt negativitySol
      (seirmField (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 6 / 10) (fun _ ↦ 0) (99 / 100)
        trueSEIRParam negativityPolicy t (negativitySol t)) t := by
    have hd := (by convert ((hasDerivAt_const t (1 : ℝ)).fun_sub
        ((hasDerivAt_id' t).const_mul (99 / 50 : ℝ))).smul_const e₀ using 1; norm_num :
        HasDerivAt (fun s : ℝ ↦ (1 - (99 / 50 : ℝ) * s) • e₀) (-(99 / 50 : ℝ) • e₀) t).fun_add
      (by convert ((hasDerivAt_id' t).const_mul (99 / 50 : ℝ)).smul_const e₄ using 1; norm_num :
        HasDerivAt (fun s : ℝ ↦ ((99 / 50 : ℝ) * s) • e₄) ((99 / 50 : ℝ) • e₄) t)
    rw [← hsol_eq] at hd; refine hd.congr_deriv ?_; ext ⟨k, c⟩; fin_cases k; fin_cases c <;>
      simp [e₀, e₄, seirmField_apply_S, seirmField_apply_E, seirmField_apply_I,
        seirmField_apply_R, seirmField_apply_M] <;> norm_num
  rw [isSEIRMSolOn_iff]
  exact ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn,
    by ext ⟨k, c⟩; fin_cases k; fin_cases c <;> simp,
    fun t _ ↦ (hderiv t).hasDerivWithinAt, fun t _ ↦ hderiv t⟩

/-- **Susceptible negativity counterexample to unrestricted Theorem 5.2**: for `negativityInit`
and `negativityPolicy` on `[0, 1]`, every SEIRM solution satisfies `S(1) < 0`. -/
theorem seirm_negativity_violation_counterexample :
    IsBudgetFeasiblePolicy 1 0 1 (fun _ ↦ 2) (fun _ _ ↦ 2) negativityPolicy ∧
      negativityInit ∈ multiPopSimplex 1 5 (fun _ ↦ 1) ∧ trueSEIRParam ∈ seirSamplingBox ∧
      (∃ x, IsSEIRMSolOn (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 6 / 10) (fun _ ↦ 0) (99 / 100)
        trueSEIRParam negativityPolicy 1 negativityInit x ∧ x 1 (0, 0) < 0) ∧
      ∀ x, IsSEIRMSolOn (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 6 / 10) (fun _ ↦ 0) (99 / 100)
        trueSEIRParam negativityPolicy 1 negativityInit x → x 1 (0, 0) < 0 := by
  refine ⟨?_, ?_, ?_, ⟨negativitySol, negativitySol_isSEIRMSolOn, by norm_num⟩, ?_⟩
  · rw [isBudgetFeasiblePolicy_iff]
    exact ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ ht hnot ↦ absurd ht hnot⟩
  · rw [mem_multiPopSimplex_iff]
    exact ⟨fun k c ↦ by fin_cases k; fin_cases c <;> simp,
      fun k ↦ by fin_cases k; rw [Fin.sum_univ_five]; simp⟩
  · rw [mem_seirSamplingBox_iff, trueSEIRParam_def]; norm_num
  · intro x hx
    obtain ⟨hS_c, hE_c, hI_c, hS_d, hE_d, hI_d⟩ := seirm_onePop_coord_sol hx
    have h0 := (isSEIRMSolOn_iff.mp hx).2.1
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hS_c
    let M : ℝ := 2 * (|C| + 99 / 50) + 2
    let F : ℝ → ℝ := fun t ↦ (x t (0, 1) * x t (0, 1) + x t (0, 2) * x t (0, 2)) * Real.exp (-M * t)
    have hF_anti : ∀ t ∈ Icc (0 : ℝ) 1, F t ≤ F 0 := fun t ht ↦ by
      have hsub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.2
      refine bound_le_of_nonpos_deriv ht.1 (g := F) ((((hE_c.mono hsub).mul (hE_c.mono hsub)).add
        ((hI_c.mono hsub).mul (hI_c.mono hsub))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) fun s hs ↦ ?_
      have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      set E := x s (0, 1); set I := x s (0, 2)
      set coef := onsetSigmoid (6 / 10) 0 s * trueSEIRParam.α *
        (x s (0, 0) - 99 / 100 * negativityPolicy 0 s)
      have hpar : 0 ≤ trueSEIRParam.α ∧ trueSEIRParam.α ≤ 1 ∧ 0 ≤ trueSEIRParam.β ∧
          trueSEIRParam.β ≤ 1 ∧ 0 ≤ trueSEIRParam.γ := by rw [trueSEIRParam_def]; norm_num
      have hCs := hC s (Ioo_subset_Icc_self hs1); rw [Real.norm_eq_abs] at hCs
      have hcoef : |coef| ≤ |C| + 99 / 50 := by
        have ha1 : |onsetSigmoid (6 / 10) 0 s * trueSEIRParam.α| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg (onsetSigmoid_nonneg _ _ _) hpar.1)]
          nlinarith [onsetSigmoid_le_one (6 / 10) 0 s]
        have hsub_le : |x s (0, 0) - 99 / 50| ≤ |C| + 99 / 50 := (abs_sub _ _).trans
          (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 99 / 50)]; linarith [le_abs_self C])
        dsimp only [coef]
        rw [show (99 / 100 : ℝ) * negativityPolicy 0 s = 99 / 50 by simp; norm_num, abs_mul]
        exact (mul_le_mul ha1 hsub_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2EI : 2 * (coef + trueSEIRParam.β) * (E * I) ≤ M * (E * E + I * I) := by
        have h1 : |2 * (coef + trueSEIRParam.β)| ≤ M := by
          rw [abs_mul, abs_of_nonneg zero_le_two]
          have := (abs_add_le coef trueSEIRParam.β).trans (by rw [abs_of_nonneg hpar.2.2.1])
          dsimp [M]; linarith
        have hsq : |E * I| ≤ E * E + I * I := by
          rw [abs_mul]; nlinarith [sq_abs E, sq_abs I, sq_nonneg (|E| - |I|)]
        exact (le_abs_self _).trans <| by
          rw [abs_mul]
          exact mul_le_mul h1 hsq (abs_nonneg _) (by dsimp [M]; linarith [abs_nonneg C])
      have hd_F : HasDerivAt F ((2 * (coef + trueSEIRParam.β) * (E * I) - M * (E * E + I * I) -
            2 * trueSEIRParam.β * (E * E) - 2 * trueSEIRParam.γ * (I * I)) *
          Real.exp (-M * s)) s :=
        ((((hE_d s hs1).fun_mul (hE_d s hs1)).fun_add
          ((hI_d s hs1).fun_mul (hI_d s hs1))).fun_mul
          ((((hasDerivAt_id' s).const_mul (-M)).congr_deriv (mul_one (-M))).exp)).congr_deriv
          (by dsimp only [E, I, coef]; ring)
      exact ⟨_, hd_F, mul_nonpos_of_nonpos_of_nonneg
        (by nlinarith [mul_self_nonneg E, mul_self_nonneg I]) (Real.exp_pos _).le⟩
    have hI_zero : ∀ t ∈ Icc (0 : ℝ) 1, x t (0, 2) = 0 := fun t ht ↦ by
      have hsum0 : x t (0, 1) * x t (0, 1) + x t (0, 2) * x t (0, 2) ≤ 0 :=
        le_of_mul_le_mul_right (((hF_anti t ht).trans_eq (by simp [F, h0])).trans_eq
          (zero_mul _).symm) (Real.exp_pos (-M * t))
      nlinarith [mul_self_nonneg (x t (0, 1)), mul_self_nonneg (x t (0, 2))]
    have hS_lin := bound_le_of_deriv_le (c := -(99 / 50)) zero_le_one hS_c fun t ht ↦
      ⟨_, hS_d t ht, by rw [hI_zero t (Ioo_subset_Icc_self ht)]; simp; norm_num⟩
    have hS0 : x 0 (0, 0) = 1 := by simp [h0]
    linarith

end NegativityCounterexample

section BlowupCounterexample

/-- Smooth nonnegative quadratic pulse supported on `[0, 1 / 5000]` with integral `40`. -/
noncomputable def blowupPulseW (t : ℝ) : ℝ :=
  if t ∈ Icc (0 : ℝ) (1 / 5000) then (6 * 40 / (1 / 5000 : ℝ) ^ 3) * t * (1 / 5000 - t) else 0
theorem blowupPulseW_def (t : ℝ) : blowupPulseW t = if t ∈ Icc (0 : ℝ) (1 / 5000) then
    (6 * 40 / (1 / 5000 : ℝ) ^ 3) * t * (1 / 5000 - t) else 0 := rfl
theorem blowupPulseW_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 5000)) :
    blowupPulseW t = (6 * 40 / (1 / 5000 : ℝ) ^ 3) * t * (1 / 5000 - t) := by
  simp only [blowupPulseW_def, ht, ↓reduceIte]
theorem blowupPulseW_of_notMem {t : ℝ} (ht : t ∉ Icc (0 : ℝ) (1 / 5000)) :
    blowupPulseW t = 0 := by simp only [blowupPulseW_def, ht, ↓reduceIte]
theorem blowupPulseW_eq_max (t : ℝ) :
    blowupPulseW t = (6 * 40 / (1 / 5000 : ℝ) ^ 3) * max 0 t * max 0 (1 / 5000 - t) := by
  rw [blowupPulseW_def]; split_ifs with ht
  · rw [max_eq_right ht.1, max_eq_right (sub_nonneg.mpr ht.2)]
  · rcases not_and_or.mp (mt mem_Icc.mp ht) with hlt | hgt
    · rw [max_eq_left (not_le.mp hlt).le, mul_zero, zero_mul]
    · rw [max_eq_left (sub_nonpos.mpr (not_le.mp hgt).le), mul_zero]
theorem blowupPulseW_nonneg (t : ℝ) : 0 ≤ blowupPulseW t := by rw [blowupPulseW_eq_max]; positivity
theorem continuous_blowupPulseW : Continuous blowupPulseW := by
  rw [funext blowupPulseW_eq_max]; fun_prop

/-- Continuous, nonnegative, bounded, budget-feasible vaccination policy on `[0, 1 / 5000]`. -/
noncomputable def blowupPolicy : VaccinePolicy 1 := fun _ t ↦ blowupPulseW t / (99 / 100)
theorem blowupPolicy_def : blowupPolicy = fun _ t ↦ blowupPulseW t / (99 / 100) := rfl
@[simp, grind =] theorem blowupPolicy_apply (k : Fin 1) (t : ℝ) :
    blowupPolicy k t = blowupPulseW t / (99 / 100) := rfl

/-- Initial simplex state `(S = 2/5, E = 0, I = 3/5, R = 0, M = 0)` on `Fin 1 × Fin 5`. -/
noncomputable def blowupInit : EuclideanSpace ℝ (Fin 1 × Fin 5) := WithLp.toLp 2 fun p ↦
  match p.2 with | ⟨0, _⟩ => 2 / 5 | ⟨2, _⟩ => 3 / 5 | _ => 0
theorem blowupInit_def : blowupInit = WithLp.toLp 2 (fun p : Fin 1 × Fin 5 ↦
    match p.2 with | ⟨0, _⟩ => 2 / 5 | ⟨2, _⟩ => 3 / 5 | _ => 0) := rfl
@[simp, grind =] theorem blowupInit_apply_S : blowupInit (0, 0) = 2 / 5 := rfl
@[simp, grind =] theorem blowupInit_apply_E : blowupInit (0, 1) = 0 := rfl
@[simp, grind =] theorem blowupInit_apply_I : blowupInit (0, 2) = 3 / 5 := rfl
@[simp, grind =] theorem blowupInit_apply_R : blowupInit (0, 3) = 0 := rfl
@[simp, grind =] theorem blowupInit_apply_M : blowupInit (0, 4) = 0 := rfl

/-- SEIR parameter triple `(α = 2, β = 1, γ = 1 / 10)` in `seirSamplingBox`. -/
noncomputable def blowupParam : SEIRParam := ⟨2, 1, 1 / 10⟩
theorem blowupParam_def : blowupParam = ⟨2, 1, 1 / 10⟩ := rfl
@[simp, grind =] theorem blowupParam_alpha : blowupParam.α = 2 := rfl
@[simp, grind =] theorem blowupParam_beta : blowupParam.β = 1 := rfl
@[simp, grind =] theorem blowupParam_gamma : blowupParam.γ = 1 / 10 := rfl

private lemma blowup_sigmoid_bounds {t : ℝ} (ht : 0 ≤ t) :
    19 / 10 ≤ 2 * onsetSigmoid (6 / 10) (-10) t ∧ 2 * onsetSigmoid (6 / 10) (-10) t < 2 := by
  refine ⟨?_, by linarith [onsetSigmoid_lt_one (6 / 10) (-10) t]⟩; rw [onsetSigmoid_def]
  have hquad : (25 : ℝ) ≤ Real.exp 6 := by
    linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  have hexp_neg : Real.exp (-(6 / 10) * (t - -10)) ≤ 1 / 25 :=
    (Real.exp_le_exp.mpr (by linarith : -(6 / 10) * (t - -10) ≤ -6)).trans <| by
      rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) hquad).trans_eq (by norm_num)
  linarith [inv_anti₀ (by linarith [Real.exp_pos (-(6 / 10) * (t - -10))])
    (by linarith : 1 + Real.exp (-(6 / 10) * (t - -10)) ≤ 26 / 25)]

private noncomputable def blowupF (s : ℝ) : ℝ :=
  (40 / (1 / 5000 : ℝ) ^ 3) * (3 * (1 / 5000) * s ^ 2 - 2 * s ^ 3)

private lemma blowupF_prop (t : ℝ) : blowupF 0 = 0 ∧ blowupF (1 / 5000) = 40 ∧
      HasDerivAt blowupF ((6 * 40 / (1 / 5000 : ℝ) ^ 3) * t * (1 / 5000 - t)) t ∧
      (∀ s ∈ Icc (0 : ℝ) (1 / 5000), 0 ≤ blowupF s ∧ blowupF s ≤ 40) := by
  refine ⟨by simp [blowupF], by dsimp [blowupF]; norm_num,
    ((((hasDerivAt_pow 2 t).const_mul (3 * (1 / 5000 : ℝ))).fun_sub
      ((hasDerivAt_pow 3 t).const_mul 2)).const_mul (40 / (1 / 5000 : ℝ) ^ 3)).congr_deriv
      (by norm_num; ring), fun s hs ↦ ⟨?_, ?_⟩⟩
  · have hnn : 0 ≤ (40 / (1 / 5000 : ℝ) ^ 3) * (s ^ 2 * (3 * (1 / 5000) - 2 * s)) :=
      mul_nonneg (by positivity) (mul_nonneg (sq_nonneg s) (by linarith [hs.2]))
    dsimp [blowupF]; linarith
  · have hnn : 0 ≤ (40 / (1 / 5000 : ℝ) ^ 3) * ((1 / 5000 - s) ^ 2 * (1 / 5000 + 2 * s)) :=
      mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (by linarith [hs.1]))
    dsimp [blowupF]; linarith

private lemma blowup_seirm_eqs {x : ℝ → EuclideanSpace ℝ (Fin 1 × Fin 5)}
    (hx : IsSEIRMSolOn (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 6 / 10) (fun _ ↦ -10) (99 / 100)
      blowupParam blowupPolicy 4 blowupInit x) :
    let S : ℝ → ℝ := fun t ↦ x t (0, 0); let E : ℝ → ℝ := fun t ↦ x t (0, 1)
    let I : ℝ → ℝ := fun t ↦ x t (0, 2); let a : ℝ → ℝ := fun t ↦ 2 * onsetSigmoid (6 / 10) (-10) t
    S 0 = 2 / 5 ∧ E 0 = 0 ∧ I 0 = 3 / 5 ∧
      ContinuousOn S (Icc 0 4) ∧ ContinuousOn E (Icc 0 4) ∧ ContinuousOn I (Icc 0 4) ∧
      (∀ t ∈ Ioo 0 4, HasDerivAt S ((a t * I t - 1) * blowupPulseW t - a t * S t * I t) t) ∧
      (∀ t ∈ Ioo 0 4, HasDerivAt E (-(a t * I t) * blowupPulseW t + a t * S t * I t - E t) t) ∧
      (∀ t ∈ Ioo 0 4, HasDerivAt I (E t - (1 / 10) * I t) t) := by
  intro S E I a; obtain ⟨hS_c, hE_c, hI_c, hS_d, hE_d, hI_d⟩ := seirm_onePop_coord_sol hx
  have h0 := (isSEIRMSolOn_iff.mp hx).2.1
  have hw (t : ℝ) : (99 / 100 : ℝ) * blowupPolicy 0 t = blowupPulseW t := by
    rw [blowupPolicy_apply]; ring
  refine ⟨by simp [S, h0], by simp [E, h0], by simp [I, h0], hS_c, hE_c, hI_c,
    fun t ht ↦ (hS_d t ht).congr_deriv ?_, fun t ht ↦ (hE_d t ht).congr_deriv ?_,
    fun t ht ↦ (hI_d t ht).congr_deriv ?_⟩
  · simp only [blowupParam_alpha, a, S, I]
    rw [show -(99 / 100 : ℝ) * blowupPolicy 0 t = -((99 / 100 : ℝ) * blowupPolicy 0 t) by ring, hw]
    ring
  · simp only [blowupParam_alpha, blowupParam_beta, a, S, E, I]; rw [hw]; ring
  · simp only [blowupParam_beta, blowupParam_gamma, E, I]; ring

private lemma blowup_phase1 {x : ℝ → EuclideanSpace ℝ (Fin 1 × Fin 5)}
    (hx : IsSEIRMSolOn (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 6 / 10) (fun _ ↦ -10) (99 / 100)
      blowupParam blowupPolicy 4 blowupInit x) :
    2 ≤ x (1 / 5000) (0, 0) ∧ x (1 / 5000) (0, 0) ≤ 13 ∧ x (1 / 5000) (0, 1) ≤ -40 ∧
      11 / 20 ≤ x (1 / 5000) (0, 2) ∧ x (1 / 5000) (0, 2) < 13 / 20 := by
  obtain ⟨hS0, hE0, hI0, hS_c, hE_c, hI_c, hS_d, hE_d, hI_d⟩ := blowup_seirm_eqs hx
  set S : ℝ → ℝ := fun t ↦ x t (0, 0); set E : ℝ → ℝ := fun t ↦ x t (0, 1)
  set I : ℝ → ℝ := fun t ↦ x t (0, 2); set a : ℝ → ℝ := fun t ↦ 2 * onsetSigmoid (6 / 10) (-10) t
  have hsub4 : Icc (0 : ℝ) (1 / 5000) ⊆ Icc 0 4 := Icc_subset_Icc le_rfl (by norm_num)
  have hF_c : ContinuousOn blowupF (Icc 0 (1 / 5000)) :=
    show ContinuousOn (fun s : ℝ ↦ (40 / (1 / 5000 : ℝ) ^ 3) *
      (3 * (1 / 5000) * s ^ 2 - 2 * s ^ 3)) (Icc 0 (1 / 5000)) by fun_prop
  have hF_d : ∀ t ∈ Icc (0 : ℝ) (1 / 5000), HasDerivAt blowupF (blowupPulseW t) t := fun t ht ↦ by
    rw [blowupPulseW_of_mem ht]; exact (blowupF_prop t).2.2.1
  let P : ℝ → Prop := fun t ↦
    1 / 5 < S t ∧ S t < 20 ∧ -100 < E t ∧ E t < 1 ∧ 11 / 20 < I t ∧ I t < 13 / 20
  have hbounds : ∀ t₁ ∈ Ioc (0 : ℝ) (1 / 5000), (∀ t ∈ Ico 0 t₁, P t) →
      2 / 5 + 9 / 200 * blowupF t₁ - 26 * t₁ ≤ S t₁ ∧ S t₁ ≤ 2 / 5 + 3 / 10 * blowupF t₁ ∧
      -(13 / 10) * blowupF t₁ - t₁ ≤ E t₁ ∧ E t₁ ≤ -(209 / 200) * blowupF t₁ + 126 * t₁ ∧
      3 / 5 - 101 * t₁ ≤ I t₁ ∧ I t₁ ≤ 3 / 5 + t₁ := by
    intro t₁ ht₁ hprev
    have hsub1 : Icc 0 t₁ ⊆ Icc 0 (1 / 5000) := Icc_subset_Icc le_rfl ht₁.2
    have hIoo4 {t : ℝ} (ht : t ∈ Ioo 0 t₁) : t ∈ Ioo (0 : ℝ) 4 :=
      ⟨ht.1, lt_of_lt_of_le ht.2 (ht₁.2.trans (by norm_num))⟩
    have hSc1 := hS_c.mono (hsub1.trans hsub4); have hEc1 := hE_c.mono (hsub1.trans hsub4)
    have hIc1 := hI_c.mono (hsub1.trans hsub4)
    have hweak : ∀ t ∈ Icc 0 t₁,
        1 / 5 ≤ S t ∧ S t ≤ 20 ∧ -100 ≤ E t ∧ E t ≤ 1 ∧ 11 / 20 ≤ I t ∧ I t ≤ 13 / 20 := fun t ht ↦
      ⟨left_limit_Icc_le ht₁.1 continuousOn_const hSc1 (fun s hs ↦ (hprev s hs).1.le) t ht,
       left_limit_Icc_le ht₁.1 hSc1 continuousOn_const (fun s hs ↦ (hprev s hs).2.1.le) t ht,
       left_limit_Icc_le ht₁.1 continuousOn_const hEc1 (fun s hs ↦ (hprev s hs).2.2.1.le) t ht,
       left_limit_Icc_le ht₁.1 hEc1 continuousOn_const (fun s hs ↦ (hprev s hs).2.2.2.1.le) t ht,
       left_limit_Icc_le ht₁.1 continuousOn_const hIc1 (fun s hs ↦ (hprev s hs).2.2.2.2.1.le) t ht,
       left_limit_Icc_le ht₁.1 hIc1 continuousOn_const (fun s hs ↦ (hprev s hs).2.2.2.2.2.le) t ht⟩
    have hlow {f : ℝ → ℝ} {c1 c2 : ℝ} (hfc : ContinuousOn f (Icc 0 t₁))
        (hfd : ∀ t ∈ Ioo 0 t₁, ∃ d, HasDerivAt f d t ∧ c1 * blowupPulseW t + c2 ≤ d) :
        f 0 + c1 * blowupF t₁ + c2 * t₁ ≤ f t₁ := by
      have hge := bound_le_of_nonneg_deriv ht₁.1.le (g := fun t ↦ f t - (c1 * blowupF t + c2 * t))
        (hfc.sub ((continuousOn_const.mul (hF_c.mono hsub1)).add
          (continuousOn_const.mul continuousOn_id)))
        fun t ht ↦ let ⟨d, hd, hle⟩ := hfd t ht; ⟨_, hd.fun_sub (((hF_d t (hsub1
          (Ioo_subset_Icc_self ht))).const_mul c1).fun_add ((hasDerivAt_id' t).const_mul c2)),
          by linarith⟩
      change f 0 - (c1 * blowupF 0 + c2 * 0) ≤ f t₁ - (c1 * blowupF t₁ + c2 * t₁) at hge
      rw [(blowupF_prop 0).1] at hge; linarith
    have hupp {f : ℝ → ℝ} {c1 c2 : ℝ} (hfc : ContinuousOn f (Icc 0 t₁))
        (hfd : ∀ t ∈ Ioo 0 t₁, ∃ d, HasDerivAt f d t ∧ d ≤ c1 * blowupPulseW t + c2) :
        f t₁ ≤ f 0 + c1 * blowupF t₁ + c2 * t₁ := by
      have h := hlow (c1 := -c1) (c2 := -c2) hfc.neg fun t ht ↦
        let ⟨d, hd, hle⟩ := hfd t ht; ⟨-d, hd.neg, by linarith⟩
      change -f 0 + -c1 * blowupF t₁ + -c2 * t₁ ≤ -f t₁ at h; linarith
    have hcore {t : ℝ} (ht : t ∈ Ioo 0 t₁) :
        9 / 200 ≤ a t * I t - 1 ∧ a t * I t - 1 ≤ 3 / 10 ∧ 0 ≤ blowupPulseW t ∧
        0 ≤ a t * S t * I t ∧ a t * S t * I t ≤ 26 := by
      have hw' := hweak t (Ioo_subset_Icc_self ht)
      have ha : 19 / 10 ≤ a t ∧ a t < 2 := blowup_sigmoid_bounds ht.1.le
      have hSI : S t * I t ≤ 13 := by nlinarith
      exact ⟨by nlinarith, by nlinarith, blowupPulseW_nonneg t,
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith), by nlinarith⟩
    refine ⟨by linarith [hS0, hlow (c1 := 9 / 200) (c2 := -26) hSc1 fun t ht ↦
          ⟨_, hS_d t (hIoo4 ht),
            (by obtain ⟨h1, _, hwnn, _, h26⟩ := hcore ht
                nlinarith [mul_le_mul_of_nonneg_right h1 hwnn])⟩],
      by linarith [hS0, hupp (c1 := 3 / 10) (c2 := 0) hSc1 fun t ht ↦
          ⟨_, hS_d t (hIoo4 ht),
            (by obtain ⟨_, h2, hwnn, h0, _⟩ := hcore ht
                nlinarith [mul_le_mul_of_nonneg_right h2 hwnn])⟩],
      by linarith [hE0, hlow (c1 := -(13 / 10)) (c2 := -1) hEc1 fun t ht ↦ ⟨_, hE_d t (hIoo4 ht),
          by obtain ⟨_, h2, hwnn, h0, _⟩ := hcore ht; have hw' := hweak t (Ioo_subset_Icc_self ht)
             nlinarith [mul_le_mul_of_nonneg_right (by linarith : a t * I t ≤ 13 / 10) hwnn]⟩],
      by linarith [hE0, hupp (c1 := -(209 / 200)) (c2 := 126) hEc1 fun t ht ↦ ⟨_, hE_d t (hIoo4 ht),
          by obtain ⟨h1, _, hwnn, _, h26⟩ := hcore ht; have hw' := hweak t (Ioo_subset_Icc_self ht)
             nlinarith [mul_le_mul_of_nonneg_right (by linarith : 209 / 200 ≤ a t * I t) hwnn]⟩],
      by linarith [bound_le_of_deriv_ge (c := -101) ht₁.1.le hIc1 fun t ht ↦
          ⟨_, hI_d t (hIoo4 ht), by linarith [hweak t (Ioo_subset_Icc_self ht)]⟩],
      by linarith [bound_le_of_deriv_le (c := 1) ht₁.1.le hIc1 fun t ht ↦
          ⟨_, hI_d t (hIoo4 ht), by linarith [hweak t (Ioo_subset_Icc_self ht)]⟩]⟩
  have hP_all : ∀ t ∈ Icc (0 : ℝ) (1 / 5000), P t :=
    forall_Icc_of_first_exit (by norm_num) (fun t ht hPt ↦
      let hev {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 (1 / 5000)))
          (hg : ContinuousOn g (Icc 0 (1 / 5000))) (h : f t < g t) :=
        eventually_lt_within_Icc ht hf hg h
      (hev continuousOn_const (hS_c.mono hsub4) hPt.1).and
        ((hev (hS_c.mono hsub4) continuousOn_const hPt.2.1).and
        ((hev continuousOn_const (hE_c.mono hsub4) hPt.2.2.1).and
        ((hev (hE_c.mono hsub4) continuousOn_const hPt.2.2.2.1).and
        ((hev continuousOn_const (hI_c.mono hsub4) hPt.2.2.2.2.1).and
         (hev (hI_c.mono hsub4) continuousOn_const hPt.2.2.2.2.2))))))
      (by dsimp [P]; rw [hS0, hE0, hI0]; norm_num) fun t₁ ht₁ hprev ↦ by
        obtain ⟨bS1, bS2, bE1, bE2, bI1, bI2⟩ := hbounds t₁ ht₁ hprev
        have hF := (blowupF_prop t₁).2.2.2 t₁ ⟨ht₁.1.le, ht₁.2⟩; have ht₁_le := ht₁.2
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨bS1, bS2, _, bE2, bI1, bI2⟩ :=
    hbounds (1 / 5000) ⟨by norm_num, le_rfl⟩ fun t ht ↦ hP_all t ⟨ht.1, ht.2.le⟩
  rw [(blowupF_prop (1 / 5000)).2.1] at bS1 bS2 bE2
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma blowup_phase2_sub {x : ℝ → EuclideanSpace ℝ (Fin 1 × Fin 5)}
    (hx : IsSEIRMSolOn (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 6 / 10) (fun _ ↦ -10) (99 / 100)
      blowupParam blowupPolicy 4 blowupInit x)
    {s : ℝ} (hs : s ∈ Icc (1 / 5000 : ℝ) (1 / 5000 + 1 / 5))
    (hI_lo : ∀ t ∈ Icc (1 / 5000 : ℝ) s, -1 / 2 ≤ x t (0, 2))
    (hI_hi : ∀ t ∈ Icc (1 / 5000 : ℝ) s, x t (0, 2) ≤ 13 / 20) :
    ∀ t ∈ Icc (1 / 5000 : ℝ) s, 1 < x t (0, 0) ∧ x t (0, 0) < 18 ∧
      x t (0, 1) ≤ -25 ∧ x t (0, 2) ≤ 13 / 20 - 20 * (t - 1 / 5000) := by
  obtain ⟨-, -, -, hS_c, hE_c, hI_c, hS_d, hE_d, hI_d⟩ := blowup_seirm_eqs hx
  obtain ⟨hSδ_lo, hSδ_hi, hEδ, -, hIδ_hi⟩ := blowup_phase1 hx
  set S : ℝ → ℝ := fun t ↦ x t (0, 0); set E : ℝ → ℝ := fun t ↦ x t (0, 1)
  set I : ℝ → ℝ := fun t ↦ x t (0, 2); set a : ℝ → ℝ := fun t ↦ 2 * onsetSigmoid (6 / 10) (-10) t
  have hs4 : s < 4 := lt_of_le_of_lt hs.2 (by norm_num)
  have hsub4 : Icc (1 / 5000 : ℝ) s ⊆ Icc 0 4 := Icc_subset_Icc (by norm_num) hs4.le
  have hmem4 {r : ℝ} (hr : r ∈ Ioo (1 / 5000 : ℝ) s) : r ∈ Ioo (0 : ℝ) 4 :=
    ⟨lt_trans (by norm_num) hr.1, lt_trans hr.2 hs4⟩
  have hw0 : ∀ t ∈ Ioo (1 / 5000 : ℝ) s, blowupPulseW t = 0 := fun t ht ↦
    blowupPulseW_of_notMem fun h ↦ absurd (ht.1.trans_le h.2) (lt_irrefl _)
  have hS_bounds : ∀ t ∈ Icc (1 / 5000 : ℝ) s, 1 < S t ∧ S t < 18 := by
    rcases eq_or_lt_of_le hs.1 with rfl | hδs
    · intro t ht; rw [le_antisymm ht.2 ht.1]; exact ⟨by linarith, by linarith⟩
    · refine forall_Icc_of_first_exit hδs (fun t ht hPt ↦
        ((eventually_lt_within_Icc ht continuousOn_const (hS_c.mono hsub4) hPt.1).and
          (eventually_lt_within_Icc ht (hS_c.mono hsub4) continuousOn_const hPt.2)))
        ⟨by linarith, by linarith⟩ fun t₁ ht₁ hprev ↦ ?_
      have hSc1 := (hS_c.mono hsub4).mono (Icc_subset_Icc le_rfl ht₁.2)
      have hS_lo_exp : S (1 / 5000) ≤ S t₁ * Real.exp ((13 / 10) * (t₁ - 1 / 5000)) := by
        simpa [sub_self, mul_zero, Real.exp_zero] using bound_le_of_nonneg_deriv ht₁.1.le
          (g := fun t ↦ S t * Real.exp ((13 / 10) * (t - 1 / 5000)))
          (hSc1.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn)
          fun t ht ↦ by
            have hts : t ∈ Ioo (1 / 5000 : ℝ) s := ⟨ht.1, lt_of_lt_of_le ht.2 ht₁.2⟩
            have ha : 19 / 10 ≤ a t ∧ a t < 2 := blowup_sigmoid_bounds (hmem4 hts).1.le
            have hIt : I t ≤ 13 / 20 := hI_hi t (Ioo_subset_Icc_self hts)
            have hSt := (hprev t ⟨ht.1.le, ht.2⟩).1
            refine ⟨_, (hS_d t (hmem4 hts)).fun_mul
              ((((hasDerivAt_id' t).sub_const (1 / 5000 : ℝ)).const_mul (13 / 10)).exp), ?_⟩
            rw [hw0 t hts, mul_zero, zero_sub,
              show -(a t * S t * I t) * Real.exp (13 / 10 * (t - 1 / 5000)) +
                  S t * (Real.exp (13 / 10 * (t - 1 / 5000)) * (13 / 10 * 1)) =
                (13 / 10 - a t * I t) * S t * Real.exp (13 / 10 * (t - 1 / 5000)) by ring]
            exact mul_nonneg (mul_nonneg (by nlinarith) (zero_le_one.trans hSt.le))
              (Real.exp_pos _).le
      have hS_hi_lin := bound_le_of_deriv_le (c := 18) ht₁.1.le hSc1 fun t ht ↦ by
        have hts : t ∈ Ioo (1 / 5000 : ℝ) s := ⟨ht.1, lt_of_lt_of_le ht.2 ht₁.2⟩
        have ha : 19 / 10 ≤ a t ∧ a t < 2 := blowup_sigmoid_bounds (hmem4 hts).1.le
        have hIt : -1 / 2 ≤ I t := hI_lo t (Ioo_subset_Icc_self hts)
        have hSt := hprev t ⟨ht.1.le, ht.2⟩
        refine ⟨_, hS_d t (hmem4 hts), ?_⟩
        rw [hw0 t hts, mul_zero, zero_sub]; rcases le_total (I t) 0 with hI0 | hI0
        · have : 0 ≤ -I t := neg_nonneg.mpr hI0
          have : a t * S t ≤ 36 := by nlinarith
          nlinarith
        · nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ a t)
            (zero_le_one.trans hSt.1.le)) hI0]
      have hlo_e : (37 / 50 : ℝ) ≤ Real.exp (-(13 / 10 * (t₁ - 1 / 5000))) :=
        (by linarith [Real.add_one_le_exp (-13 / 50)] : (37 / 50 : ℝ) ≤ Real.exp (-13 / 50)).trans
          (Real.exp_le_exp.mpr (by linarith [ht₁.2, hs.2]))
      have hexp_ub : Real.exp ((13 / 10) * (t₁ - 1 / 5000)) ≤ (37 / 50 : ℝ)⁻¹ := by
        rw [Real.exp_neg] at hlo_e; simpa using inv_anti₀ (by norm_num) hlo_e
      exact ⟨by nlinarith [hSδ_lo, Real.exp_pos ((13 / 10) * (t₁ - 1 / 5000))],
        by linarith [hSδ_hi, ht₁.2, hs.2]⟩
  have hE_le : ∀ t ∈ Icc (1 / 5000 : ℝ) s, E t ≤ -25 := fun t ht ↦ by
    have h_exp : Real.exp (t - 1 / 5000) * (E t - 24) ≤ E (1 / 5000) - 24 := by
      simpa [sub_self, Real.exp_zero] using bound_le_of_nonpos_deriv ht.1
        (g := fun r ↦ Real.exp (r - 1 / 5000) * (E r - 24))
        ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn.mul
          (((hE_c.mono hsub4).mono (Icc_subset_Icc le_rfl ht.2)).sub continuousOn_const))
        fun r hr ↦ by
          have hrs : r ∈ Ioo (1 / 5000 : ℝ) s := ⟨hr.1, lt_of_lt_of_le hr.2 ht.2⟩
          have ha : 19 / 10 ≤ a r ∧ a r < 2 := blowup_sigmoid_bounds (hmem4 hrs).1.le
          have hSr := hS_bounds r (Ioo_subset_Icc_self hrs)
          have hIr : I r ≤ 13 / 20 := hI_hi r (Ioo_subset_Icc_self hrs)
          refine ⟨_, (((hasDerivAt_id' r).sub_const (1 / 5000 : ℝ)).exp).fun_mul
            ((hE_d r (hmem4 hrs)).sub_const 24), ?_⟩
          rw [hw0 r hrs]
          have hSI : a r * S r * I r ≤ 24 := by
            rcases le_total (I r) 0 with hI0 | hI0
            · exact (mul_nonpos_of_nonneg_of_nonpos
                (mul_nonneg (by linarith) (zero_le_one.trans hSr.1.le)) hI0).trans (by norm_num)
            · have haS : a r * S r ≤ 36 := by nlinarith
              have haS_nn : 0 ≤ a r * S r := by nlinarith
              nlinarith
          rw [show Real.exp (r - 1 / 5000) * 1 * (E r - 24) +
                Real.exp (r - 1 / 5000) * (-(a r * I r) * 0 + a r * S r * I r - E r) =
              Real.exp (r - 1 / 5000) * (a r * S r * I r - 24) by ring]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hexp_neg : (4 / 5 : ℝ) ≤ Real.exp (-(t - 1 / 5000)) :=
      (by linarith [Real.add_one_le_exp (-1 / 5)] : (4 / 5 : ℝ) ≤ Real.exp (-1 / 5)).trans
        (Real.exp_le_exp.mpr (by linarith [ht.2, hs.2]))
    have hexp_ub : Real.exp (t - 1 / 5000) ≤ (4 / 5 : ℝ)⁻¹ := by
      rw [Real.exp_neg] at hexp_neg; simpa using inv_anti₀ (by norm_num) hexp_neg
    nlinarith [hEδ, Real.exp_pos (t - 1 / 5000)]
  refine fun t ht ↦ ⟨(hS_bounds t ht).1, (hS_bounds t ht).2, hE_le t ht, ?_⟩
  have hanti := bound_le_of_deriv_le (c := -20) ht.1
    ((hI_c.mono hsub4).mono (Icc_subset_Icc le_rfl ht.2)) fun r hr ↦
    ⟨_, hI_d r (hmem4 ⟨hr.1, lt_of_lt_of_le hr.2 ht.2⟩), by
      have hr_mem : r ∈ Icc (1 / 5000 : ℝ) s := ⟨hr.1.le, le_trans hr.2.le ht.2⟩
      linarith [hE_le r hr_mem, hI_lo r hr_mem]⟩
  linarith [hIδ_hi]

private lemma blowup_phase2 {x : ℝ → EuclideanSpace ℝ (Fin 1 × Fin 5)}
    (hx : IsSEIRMSolOn (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 6 / 10) (fun _ ↦ -10) (99 / 100)
      blowupParam blowupPolicy 4 blowupInit x) : ∃ τ ∈ Ioo (1 / 5000 : ℝ) (1 / 5000 + 1 / 5),
      1 ≤ x τ (0, 0) ∧ x τ (0, 1) ≤ -25 ∧ x τ (0, 2) = -1 / 2 := by
  obtain ⟨_, _, _, hIδ_lo, hIδ_hi⟩ := blowup_phase1 hx
  obtain ⟨-, -, -, -, -, hI_c, -, -, -⟩ := blowup_seirm_eqs hx
  have hIc : ContinuousOn (fun t ↦ x t (0, 2)) (Icc (1 / 5000) (1 / 5000 + 1 / 5)) :=
    hI_c.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  have h_hi_of_lo {s : ℝ} (hs : s ∈ Icc (1 / 5000 : ℝ) (1 / 5000 + 1 / 5))
      (hlo : ∀ t ∈ Icc (1 / 5000 : ℝ) s, -1 / 2 ≤ x t (0, 2)) :
      ∀ t ∈ Icc (1 / 5000 : ℝ) s, x t (0, 2) ≤ 13 / 20 := by
    rcases eq_or_lt_of_le hs.1 with rfl | hδs
    · intro t ht; rw [le_antisymm ht.2 ht.1]; exact hIδ_hi.le
    · refine fun t ht ↦ (forall_Icc_of_first_exit hδs (P := fun r ↦ x r (0, 2) < 13 / 20)
        (fun r hr hPr ↦ eventually_lt_within_Icc hr (hIc.mono (Icc_subset_Icc le_rfl hs.2))
          continuousOn_const hPr) hIδ_hi (fun t₁ ht₁ hprev ↦ ?_) t ht).le
      have hI_le := left_limit_Icc_le ht₁.1
        (hIc.mono (Icc_subset_Icc le_rfl (ht₁.2.trans hs.2))) continuousOn_const
        fun u hu ↦ (hprev u hu).le
      linarith [(blowup_phase2_sub hx ⟨ht₁.1.le, ht₁.2.trans hs.2⟩
        (fun r hr ↦ hlo r ⟨hr.1, hr.2.trans ht₁.2⟩) hI_le t₁
        (right_mem_Icc.mpr ht₁.1.le)).2.2.2, ht₁.1]
  let U₂ : Set ℝ := {t ∈ Icc (1 / 5000 : ℝ) (1 / 5000 + 1 / 5) | x t (0, 2) ≤ -1 / 2}
  have hU₂_ne : U₂.Nonempty := by
    by_contra hempty
    have hlo : ∀ t ∈ Icc (1 / 5000 : ℝ) (1 / 5000 + 1 / 5), -1 / 2 ≤ x t (0, 2) := fun t ht ↦ by
      by_contra hlt; exact hempty ⟨t, ht, by linarith⟩
    have hend := (blowup_phase2_sub hx (right_mem_Icc.mpr (by norm_num)) hlo
      (h_hi_of_lo (right_mem_Icc.mpr (by norm_num)) hlo)
      (1 / 5000 + 1 / 5) (right_mem_Icc.mpr (by norm_num))).2.2.2
    linarith [hlo (1 / 5000 + 1 / 5) (right_mem_Icc.mpr (by norm_num))]
  let τ : ℝ := sInf U₂; have hτ_bdd : BddBelow U₂ := ⟨1 / 5000, fun _ ht ↦ ht.1.1⟩
  have hτ_le : τ ≤ 1 / 5000 + 1 / 5 := (csInf_le hτ_bdd hU₂_ne.some_mem).trans hU₂_ne.some_mem.1.2
  have hpush {u : ℝ} (hu : u ∈ Icc (1 / 5000 : ℝ) (1 / 5000 + 1 / 5))
      (hgt : -1 / 2 < x u (0, 2)) (hle : ∀ t ∈ U₂, u ≤ t) : ∃ r > 0, u + r / 2 ≤ τ := by
    obtain ⟨r, hr, hr_sub⟩ := exists_radius_of_eventually_Icc
      (eventually_lt_within_Icc hu (continuousOn_const (c := (-1 / 2 : ℝ))) hIc hgt)
    refine ⟨r, hr, le_csInf hU₂_ne fun t ht ↦ ?_⟩; by_contra hlt; have hd : |t - u| < r := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hle t ht))]; linarith [not_le.mp hlt, hr]
    linarith [ht.2, hr_sub t ht.1 hd]
  obtain ⟨ε, hε, hε_le⟩ := hpush (left_mem_Icc.mpr (by norm_num)) (by linarith) fun _ ht ↦ ht.1.1
  have hτ_gt : 1 / 5000 < τ := lt_of_lt_of_le (lt_add_of_pos_right _ (half_pos hε)) hε_le
  have hlo_τ := left_limit_Icc_le hτ_gt (continuousOn_const (c := (-1 / 2 : ℝ)))
    (hIc.mono (Icc_subset_Icc le_rfl hτ_le)) fun s hs ↦ by
      by_contra hc; exact absurd (csInf_le hτ_bdd ⟨⟨hs.1, hs.2.le.trans hτ_le⟩, by linarith⟩)
        (not_le_of_gt hs.2)
  have hIτ_le : x τ (0, 2) ≤ -1 / 2 := by
    by_contra hgt
    obtain ⟨r, hr, hr_le⟩ := hpush ⟨hτ_gt.le, hτ_le⟩ (by linarith) fun _ ht ↦ csInf_le hτ_bdd ht
    linarith
  have hIτ_eq : x τ (0, 2) = -1 / 2 := le_antisymm hIτ_le (hlo_τ τ (right_mem_Icc.mpr hτ_gt.le))
  have hsub_τ := blowup_phase2_sub hx ⟨hτ_gt.le, hτ_le⟩ hlo_τ
    (h_hi_of_lo ⟨hτ_gt.le, hτ_le⟩ hlo_τ) τ (right_mem_Icc.mpr hτ_gt.le)
  have hτ_lt : τ < 1 / 5000 + 1 / 5 := by
    by_contra hge; have hτ_eq : τ = 1 / 5000 + 1 / 5 := le_antisymm hτ_le (not_lt.mp hge)
    linarith [hsub_τ.2.2.2, hτ_eq, show x (1 / 5000 + 1 / 5) (0, 2) = -1 / 2 from hτ_eq ▸ hIτ_eq]
  exact ⟨τ, ⟨hτ_gt, hτ_lt⟩, hsub_τ.1.le, hsub_τ.2.2.1, hIτ_eq⟩

private lemma blowup_phase3 {x : ℝ → EuclideanSpace ℝ (Fin 1 × Fin 5)}
    (hx : IsSEIRMSolOn (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 6 / 10) (fun _ ↦ -10) (99 / 100)
      blowupParam blowupPolicy 4 blowupInit x)
    {τ : ℝ} (hτ : τ ∈ Ioo (1 / 5000 : ℝ) (1 / 5000 + 1 / 5))
    (hSτ : 1 ≤ x τ (0, 0)) (hEτ : x τ (0, 1) ≤ -25) (hIτ : x τ (0, 2) = -1 / 2) : False := by
  let tStar : ℝ := τ + 3; have htStar4 : tStar < 4 := by dsimp [tStar]; linarith [hτ.2]
  have hτ0 : (0 : ℝ) < τ := lt_trans (by norm_num) hτ.1
  obtain ⟨-, -, -, hS_c, hE_c, hI_c, hS_d, hE_d, hI_d⟩ := blowup_seirm_eqs hx
  set X : ℝ → ℝ := fun t ↦ x t (0, 0); set Y : ℝ → ℝ := fun t ↦ -x t (0, 1)
  set Z : ℝ → ℝ := fun t ↦ -x t (0, 2); set a : ℝ → ℝ := fun t ↦ 2 * onsetSigmoid (6 / 10) (-10) t
  let uX : ℝ → ℝ := fun t ↦ 6 / (tStar - t) ^ 2; let uY : ℝ → ℝ := fun t ↦ 2 / (tStar - t) ^ 2
  let uZ : ℝ → ℝ := fun t ↦ (6 / 5) / (tStar - t)
  have hd_lin {t : ℝ} : HasDerivAt (fun s ↦ tStar - s) (-1) t := by
    convert (hasDerivAt_const t tStar).fun_sub (hasDerivAt_id' t) using 1; norm_num
  have huPow2 {c t₁ : ℝ} (hd_ne : tStar - t₁ ≠ 0) :
      HasDerivAt (fun s ↦ c / (tStar - s) ^ 2) (2 * c / (tStar - t₁) ^ 3) t₁ := by
    have hsq : HasDerivAt (fun s ↦ (tStar - s) ^ 2) (-(2 * (tStar - t₁))) t₁ :=
      ((hd_lin (t := t₁)).pow 2).congr_deriv (by norm_num)
    exact ((hasDerivAt_const t₁ c).div hsq (pow_ne_zero 2 hd_ne)).congr_deriv (by field_simp; ring)
  have hsub_all : ∀ T' ∈ Ioo τ tStar, ∀ t ∈ Icc τ T',
      uX t < X t ∧ uY t < Y t ∧ uZ t < Z t := fun T' hT' ↦ by
    have hT4 : Icc τ T' ⊆ Icc (0 : ℝ) 4 := Icc_subset_Icc hτ0.le (hT'.2.le.trans htStar4.le)
    have hXc := hS_c.mono hT4; have hYc := hE_c.neg.mono hT4; have hZc := hI_c.neg.mono hT4
    have huDiv {c : ℝ} : ContinuousOn (fun t ↦ c / (tStar - t) ^ 2) (Icc τ T') :=
      continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
        fun t ht ↦ pow_ne_zero 2 (sub_pos.mpr (ht.2.trans_lt hT'.2)).ne'
    have huZc : ContinuousOn uZ (Icc τ T') := continuousOn_const.div
      (continuousOn_const.sub continuousOn_id) fun t ht ↦ (sub_pos.mpr (ht.2.trans_lt hT'.2)).ne'
    refine forall_Icc_of_first_exit hT'.1 (fun t ht hPt ↦
        ((eventually_lt_within_Icc ht (huDiv (c := 6)) hXc hPt.1).and
          ((eventually_lt_within_Icc ht (huDiv (c := 2)) hYc hPt.2.1).and
            (eventually_lt_within_Icc ht huZc hZc hPt.2.2))))
      (by have hdiff : tStar - τ = 3 := by dsimp [tStar]; ring
          exact ⟨by dsimp [uX, X]; rw [hdiff]; linarith, by dsimp [uY, Y]; rw [hdiff]; linarith,
            by dsimp [uZ, Z]; rw [hdiff, hIτ]; norm_num⟩) fun t₁ ht₁ hprev ↦ by
        have ht₁_lt : t₁ < tStar := ht₁.2.trans_lt hT'.2
        have hsub1 : Icc τ t₁ ⊆ Icc τ T' := Icc_subset_Icc le_rfl ht₁.2
        have hXle := left_limit_le_func_of_Ico ht₁.1 ((huDiv (c := 6)).mono hsub1)
          (hXc.mono hsub1) fun t ht ↦ (hprev t ht).1.le
        have hYle := left_limit_le_func_of_Ico ht₁.1 ((huDiv (c := 2)).mono hsub1)
          (hYc.mono hsub1) fun t ht ↦ (hprev t ht).2.1.le
        have hZle := left_limit_le_func_of_Ico ht₁.1 (huZc.mono hsub1) (hZc.mono hsub1)
          fun t ht ↦ (hprev t ht).2.2.le
        by_contra hnot
        have ht₁4 : t₁ ∈ Ioo (0 : ℝ) 4 := ⟨lt_trans hτ0 ht₁.1, ht₁_lt.trans htStar4⟩
        have hw0 : blowupPulseW t₁ = 0 := blowupPulseW_of_notMem fun h ↦
          absurd (hτ.1.trans ht₁.1 |>.trans_le h.2) (lt_irrefl _)
        set d : ℝ := tStar - t₁
        have hd_pos : 0 < d := sub_pos.mpr ht₁_lt
        have hd_ne : d ≠ 0 := hd_pos.ne'
        have hd_le3 : d < 3 := by dsimp [d, tStar]; linarith [ht₁.1]
        have ha : 19 / 10 ≤ a t₁ := (blowup_sigmoid_bounds ht₁4.1.le).1
        have h1 : (19 / 10 : ℝ) * (6 / d ^ 2) ≤ a t₁ * X t₁ := by
          nlinarith [show (0 : ℝ) < 6 / d ^ 2 by positivity, show 6 / d ^ 2 ≤ X t₁ from hXle]
        have hprod_le : (342 / 25 : ℝ) / d ^ 3 ≤ a t₁ * X t₁ * Z t₁ :=
          (show (342 / 25 : ℝ) / d ^ 3 = (19 / 10 : ℝ) * (6 / d ^ 2) * ((6 / 5 : ℝ) / d) by
              field_simp; ring).trans_le
            (mul_le_mul h1 hZle (by positivity)
              (mul_nonneg (by linarith) (le_trans (by positivity) hXle)))
        rcases le_or_gt (X t₁) (uX t₁) with hXeq | hXgt
        · have hdX : HasDerivAt (fun s ↦ X s - uX s) (a t₁ * X t₁ * Z t₁ - 12 / d ^ 3) t₁ := by
            convert (hS_d t₁ ht₁4).fun_sub (huPow2 (c := 6) hd_ne) using 1
            simp only [X, Z, a, hw0, mul_zero, zero_sub, d]; ring
          have hle0 := nonpos_deriv_of_nonneg_left ht₁.1 hdX
            (sub_eq_zero.mpr (le_antisymm hXeq hXle)) fun t ht ↦ sub_nonneg.mpr (hprev t ht).1.le
          have hpos : 0 < (42 / 25 : ℝ) / d ^ 3 := by positivity
          linarith [show (12 : ℝ) / d ^ 3 + (42 / 25) / d ^ 3 = 342 / 25 / d ^ 3 by ring]
        · rcases le_or_gt (Y t₁) (uY t₁) with hYeq | hYgt
          · have heq : Y t₁ = uY t₁ := le_antisymm hYeq hYle
            have hdY : HasDerivAt (fun s ↦ Y s - uY s)
                (a t₁ * X t₁ * Z t₁ - Y t₁ - 4 / d ^ 3) t₁ := by
              convert (hE_d t₁ ht₁4).neg.fun_sub (huPow2 (c := 2) hd_ne) using 1
              simp only [X, Y, Z, a, hw0, mul_zero, neg_sub, d]; ring
            have hle0 := nonpos_deriv_of_nonneg_left ht₁.1 hdY (sub_eq_zero.mpr heq)
              fun t ht ↦ sub_nonneg.mpr (hprev t ht).2.1.le
            have hY_ub : Y t₁ ≤ 6 / d ^ 3 := by
              rw [heq, show uY t₁ = 2 * d / d ^ 3 by dsimp [uY, d]; field_simp]
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)
            have hpos : 0 < (92 / 25 : ℝ) / d ^ 3 := by positivity
            linarith [show (6 : ℝ) / d ^ 3 + 4 / d ^ 3 + (92 / 25) / d ^ 3 =
              342 / 25 / d ^ 3 by ring]
          · have heq : Z t₁ = uZ t₁ := le_antisymm
              (by by_contra hZgt; exact hnot ⟨hXgt, hYgt, not_le.mp hZgt⟩) hZle
            have huZd : HasDerivAt uZ ((6 / 5) / d ^ 2) t₁ :=
              ((hasDerivAt_const t₁ (6 / 5)).div hd_lin hd_ne).congr_deriv (by
                dsimp [d]; field_simp; ring)
            have hdZ : HasDerivAt (fun s ↦ Z s - uZ s)
                (Y t₁ - (1 / 10) * Z t₁ - (6 / 5) / d ^ 2) t₁ := by
              convert (hI_d t₁ ht₁4).neg.fun_sub huZd using 1; simp only [Y, Z]; ring
            have hle0 := nonpos_deriv_of_nonneg_left ht₁.1 hdZ (sub_eq_zero.mpr heq)
              fun t ht ↦ sub_nonneg.mpr (hprev t ht).2.2.le
            have hZ_ub : (1 / 10 : ℝ) * Z t₁ ≤ (9 / 25 : ℝ) / d ^ 2 := by
              rw [heq, show (1 / 10 : ℝ) * uZ t₁ = ((3 / 25 : ℝ) * d) / d ^ 2 by
                dsimp [uZ, d]; field_simp; ring]
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)
            have hYu : (2 : ℝ) / d ^ 2 ≤ Y t₁ := hYle
            have hpos : 0 < (11 / 25 : ℝ) / d ^ 2 := by positivity
            linarith [show (9 / 25 : ℝ) / d ^ 2 + (6 / 5) / d ^ 2 + (11 / 25) / d ^ 2 =
              2 / d ^ 2 by ring]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hS_c.mono (Icc_subset_Icc hτ0.le htStar4.le))
  let r : ℝ := 1 / (|C| + 7)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by dsimp [r]; rw [div_lt_one (by positivity)]; linarith [abs_nonneg C]
  let t := tStar - r
  have ht_mem : t ∈ Ioo τ tStar := ⟨by dsimp [t, tStar]; linarith, by dsimp [t]; linarith⟩
  have hX_gt := (hsub_all t ht_mem t (right_mem_Icc.mpr ht_mem.1.le)).1
  have hX_le : X t ≤ |C| := (le_abs_self _).trans
    ((by simpa [Real.norm_eq_abs] using hC t ⟨ht_mem.1.le, ht_mem.2.le⟩ : |X t| ≤ C).trans
      (le_abs_self C))
  dsimp [uX] at hX_gt
  rw [show tStar - t = r by dsimp [t]; ring,
    show 6 / r ^ 2 = 6 * (|C| + 7) ^ 2 by dsimp [r]; field_simp] at hX_gt
  nlinarith [abs_nonneg C]

/-- **Finite-time blowup counterexample to unrestricted Theorem 5.2**. -/
theorem seirm_finite_time_blowup_counterexample : IsBudgetFeasiblePolicy 4 0 (1 / 5000)
        (fun _ ↦ 3 * 40 / (2 * (1 / 5000) * (99 / 100)))
        (fun _ _ ↦ 3 * 40 / (2 * (1 / 5000) * (99 / 100))) blowupPolicy ∧
      (∀ k, Continuous (blowupPolicy k)) ∧ blowupInit ∈ multiPopSimplex 1 5 (fun _ ↦ 1) ∧
      blowupParam ∈ seirSamplingBox ∧
      ¬ ∃ x, IsSEIRMSolOn (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 6 / 10) (fun _ ↦ -10) (99 / 100)
        blowupParam blowupPolicy 4 blowupInit x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isBudgetFeasiblePolicy_iff]
    have hbound : ∀ t ∈ Icc (0 : ℝ) (1 / 5000),
        blowupPolicy 0 t ≤ 3 * 40 / (2 * (1 / 5000) * (99 / 100)) := fun t ht ↦ by
      rw [blowupPolicy_apply, blowupPulseW_of_mem ht]
      have hquad : t * (1 / 5000 - t) ≤ (1 / 5000 : ℝ) ^ 2 / 4 := by
        nlinarith [sq_nonneg (2 * t - 1 / 5000)]
      have hnum : (6 * 40 / (1 / 5000 : ℝ) ^ 3) * t * (1 / 5000 - t) ≤
          3 * 40 / (2 * (1 / 5000)) := (show (6 * 40 / (1 / 5000 : ℝ) ^ 3) * t * (1 / 5000 - t) =
            (6 * 40 / (1 / 5000 : ℝ) ^ 3) * (t * (1 / 5000 - t)) by ring).trans_le
          ((mul_le_mul_of_nonneg_left hquad (by positivity)).trans_eq (by norm_num))
      exact (div_le_div_of_nonneg_right hnum (by norm_num)).trans_eq (by ring)
    refine ⟨fun t ht ↦ by simpa only [Fin.sum_univ_one] using hbound t ht, fun k t ht ↦ ?_,
      fun k _ _ hnot ↦ by rw [blowupPolicy_apply, blowupPulseW_of_notMem hnot, zero_div]⟩
    fin_cases k; exact ⟨div_nonneg (blowupPulseW_nonneg t) (by norm_num), hbound t ht⟩
  · intro k
    rw [show blowupPolicy k = fun t ↦ blowupPulseW t / (99 / 100) from
      funext (blowupPolicy_apply k)]
    exact continuous_blowupPulseW.div_const _
  · rw [mem_multiPopSimplex_iff]
    exact ⟨fun k c ↦ by fin_cases k; fin_cases c <;> simp <;> norm_num,
      fun k ↦ by fin_cases k; rw [Fin.sum_univ_five]; simp; norm_num⟩
  · rw [mem_seirSamplingBox_iff, blowupParam_def]; norm_num
  · rintro ⟨x, hx⟩; obtain ⟨τ, hτ, hSτ, hEτ, hIτ⟩ := blowup_phase2 hx
    exact blowup_phase3 hx hτ hSτ hEτ hIτ

end BlowupCounterexample

/-! ## Scenario Decomposability, Augmentation, Epigraph, and VSS -/

section ScenarioDecomposability

/-- **Lemma 5.3 (product-space scenario decomposition)**. -/
theorem seirm_scenario_constraints_eq_pi {K : ℕ} {Ω : Type*} (N : Fin K → ℝ)
    (lam : Fin K → Fin K → ℝ) (c₁ : Fin K → ℝ) (c₂ : Ω → Fin K → ℝ) (η : ℝ)
    (θ : Ω → SEIRParam) (V : VaccinePolicy K) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin K × Fin 5)) :
    {x : Ω → ℝ → EuclideanSpace ℝ (Fin K × Fin 5) |
        ∀ ω, IsSEIRMSolOn N lam c₁ (c₂ ω) η (θ ω) V T x₀ (x ω)} =
      Set.univ.pi fun ω ↦ {y | IsSEIRMSolOn N lam c₁ (c₂ ω) η (θ ω) V T x₀ y} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]

/-- **Scenario constraint independence**. -/
theorem seirm_scenario_constraint_independent {K : ℕ} {Ω : Type*} {N : Fin K → ℝ}
    {lam : Fin K → Fin K → ℝ} {c₁ : Fin K → ℝ} {c₂ c₂' : Ω → Fin K → ℝ} {η : ℝ}
    {θ θ' : Ω → SEIRParam} {V : VaccinePolicy K} {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin K × Fin 5)}
    {x x' : Ω → ℝ → EuclideanSpace ℝ (Fin K × Fin 5)} {ω₀ : Ω}
    (hc₂ : c₂' ω₀ = c₂ ω₀) (hθ : θ' ω₀ = θ ω₀) (hx : x' ω₀ = x ω₀) :
    IsSEIRMSolOn N lam c₁ (c₂' ω₀) η (θ' ω₀) V T x₀ (x' ω₀) ↔
      IsSEIRMSolOn N lam c₁ (c₂ ω₀) η (θ ω₀) V T x₀ (x ω₀) := by rw [hc₂, hθ, hx]

/-- Updating scenario parameters or trajectory at `ω₁ ≠ ω₀` leaves `ω₀` unchanged. -/
theorem seirm_scenario_constraint_update {K : ℕ} {Ω : Type*} [DecidableEq Ω] (N : Fin K → ℝ)
    (lam : Fin K → Fin K → ℝ) (c₁ : Fin K → ℝ) (c₂ : Ω → Fin K → ℝ) (η : ℝ)
    (θ : Ω → SEIRParam) (V : VaccinePolicy K) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin K × Fin 5))
    (x : Ω → ℝ → EuclideanSpace ℝ (Fin K × Fin 5)) {ω₀ ω₁ : Ω} (hne : ω₁ ≠ ω₀)
    (c₂New : Fin K → ℝ) (θNew : SEIRParam) (xNew : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)) :
    IsSEIRMSolOn N lam c₁ (Function.update c₂ ω₁ c₂New ω₀) η
        (Function.update θ ω₁ θNew ω₀) V T x₀ (Function.update x ω₁ xNew ω₀) ↔
      IsSEIRMSolOn N lam c₁ (c₂ ω₀) η (θ ω₀) V T x₀ (x ω₀) :=
  seirm_scenario_constraint_independent (Function.update_of_ne hne.symm c₂New c₂)
    (Function.update_of_ne hne.symm θNew θ) (Function.update_of_ne hne.symm xNew x)

/-- Independent scenario solvability is equivalent to existence of a joint trajectory family. -/
theorem exists_joint_seirm_sol_iff_forall {K : ℕ} {Ω : Type*} (N : Fin K → ℝ)
    (lam : Fin K → Fin K → ℝ) (c₁ : Fin K → ℝ) (c₂ : Ω → Fin K → ℝ) (η : ℝ)
    (θ : Ω → SEIRParam) (V : VaccinePolicy K) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin K × Fin 5)) :
    (∃ x : Ω → ℝ → EuclideanSpace ℝ (Fin K × Fin 5),
        ∀ ω, IsSEIRMSolOn N lam c₁ (c₂ ω) η (θ ω) V T x₀ (x ω)) ↔
      ∀ ω, ∃ y, IsSEIRMSolOn N lam c₁ (c₂ ω) η (θ ω) V T x₀ y :=
  ⟨fun ⟨x, hx⟩ ω ↦ ⟨x ω, hx ω⟩, fun h ↦ ⟨fun ω ↦ (h ω).choose, fun ω ↦ (h ω).choose_spec⟩⟩

/-- **Additive epigraph separability of `stochasticPeakObjective`**. -/
theorem stochastic_epigraph_min_eq_weighted_sum {K : ℕ} {Ω : Type*} [Fintype Ω] {T : ℝ}
    (hT : 0 ≤ T) {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {x : Ω → ℝ → EuclideanSpace ℝ (Fin K × Fin 5)} (hx : ∀ ω, ContinuousOn (x ω) (Icc 0 T)) :
    (∀ ω, ∀ t ∈ Icc 0 T, totalInfected (x ω) t ≤ peakInfected T (x ω)) ∧
      IsMinOn (stochasticPeakObjective p)
        {Ipeak : Ω → ℝ | ∀ ω, ∀ t ∈ Icc 0 T, totalInfected (x ω) t ≤ Ipeak ω}
        (fun ω ↦ peakInfected T (x ω)) ∧ IsLeast (stochasticPeakObjective p ''
          {Ipeak : Ω → ℝ | ∀ ω, ∀ t ∈ Icc 0 T, totalInfected (x ω) t ≤ Ipeak ω})
        (stochasticPeakObjective p (fun ω ↦ peakInfected T (x ω))) := by
  have hdom : ∀ ω, ∀ t ∈ Icc 0 T, totalInfected (x ω) t ≤ peakInfected T (x ω) := fun ω ↦
    (peakInfected_le_iff_of_continuousOn hT (hx ω) (peakInfected T (x ω))).mp le_rfl
  have hmin : IsMinOn (stochasticPeakObjective p)
      {Ipeak : Ω → ℝ | ∀ ω, ∀ t ∈ Icc 0 T, totalInfected (x ω) t ≤ Ipeak ω}
      (fun ω ↦ peakInfected T (x ω)) := isMinOn_iff.mpr fun Ipeak hIpeak ↦
    stochasticPeakObjective_mono hp fun ω ↦
      (peakInfected_le_iff_of_continuousOn hT (hx ω) (Ipeak ω)).mpr (hIpeak ω)
  refine ⟨hdom, hmin, ⟨⟨fun ω ↦ peakInfected T (x ω), hdom, rfl⟩, ?_⟩⟩
  rintro _ ⟨Ipeak, hIpeak, rfl⟩; exact isMinOn_iff.mp hmin Ipeak hIpeak

/-- **Product scenario augmentation compatibility**. -/
theorem stochasticPeakObjective_augmented_eq_avg {Ω κ : Type*} [Fintype Ω] [DecidableEq κ]
    [Fintype κ] (m : ℕ) (p : Ω → ℝ) (peak : Ω × (κ → Fin m) → ℝ) :
    stochasticPeakObjective (augmentedScenarioProb m p) peak =
      ∑ ω : Ω, p ω * ((∑ c : κ → Fin m, peak (ω, c)) / (m : ℝ) ^ Fintype.card κ) := by
  rw [stochasticPeakObjective_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [augmentedScenarioProb_apply, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- **Value of Stochastic Solution (VSS) nonnegativity**. -/
theorem vss_nonneg {K : ℕ} {T tStart tEnd : ℝ} {B : ℝ → ℝ} {U : Fin K → ℝ → ℝ}
    (sfObj : VaccinePolicy K → ℝ) {V_S V_N : VaccinePolicy K}
    (hmin : IsMinOn sfObj {V | IsBudgetFeasiblePolicy T tStart tEnd B U V} V_S)
    (hVN : IsBudgetFeasiblePolicy T tStart tEnd B U V_N) : 0 ≤ sfObj V_N - sfObj V_S :=
  sub_nonneg.mpr (isMinOn_iff.mp hmin V_N hVN)

/-- **No-vaccine benchmark domination**. -/
theorem stochastic_opt_le_noVaccine {K : ℕ} {T tStart tEnd : ℝ} {B : ℝ → ℝ}
    {U : Fin K → ℝ → ℝ} (hB : ∀ t ∈ Icc tStart tEnd, 0 ≤ B t)
    (hU : ∀ k, ∀ t ∈ Icc tStart tEnd, 0 ≤ U k t) (sfObj : VaccinePolicy K → ℝ)
    {V_S : VaccinePolicy K}
    (hmin : IsMinOn sfObj {V | IsBudgetFeasiblePolicy T tStart tEnd B U V} V_S) :
    sfObj V_S ≤ sfObj (noVaccinePolicy K) :=
  isMinOn_iff.mp hmin (noVaccinePolicy K) (isBudgetFeasiblePolicy_noVaccinePolicy hB hU)

end ScenarioDecomposability

/-! ## Algorithm 1 and Elitist Genetic Algorithm Soundness -/

section Algorithm1

/-- Evaluate objective values and constraint violations across a batch of size `B`. -/
def algo1EvalBatch {α : Type*} {B : ℕ} (obj viol : α → ℝ) (batch : Fin B → α) :
    (Fin B → ℝ) × (Fin B → ℝ) := (fun k ↦ obj (batch k), fun k ↦ viol (batch k))
theorem algo1EvalBatch_def {α : Type*} {B : ℕ} (obj viol : α → ℝ) (batch : Fin B → α) :
    algo1EvalBatch obj viol batch = (fun k ↦ obj (batch k), fun k ↦ viol (batch k)) := rfl
@[simp, grind =] theorem algo1EvalBatch_fst {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (batch : Fin B → α) (k : Fin B) : (algo1EvalBatch obj viol batch).1 k = obj (batch k) := rfl
@[simp, grind =] theorem algo1EvalBatch_snd {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (batch : Fin B → α) (k : Fin B) : (algo1EvalBatch obj viol batch).2 k = viol (batch k) := rfl

/-- Specialization of `algo1EvalBatch` to stochastic vaccine allocation. -/
noncomputable def seirmEvalBatch {K m B : ℕ} {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (peak : Ω → VaccinePolicy K → ℝ) (tStart tEnd : ℝ) (budget : ℝ → ℝ) (cap : Fin K → ℝ → ℝ)
    (grid : Fin m → ℝ) (batch : Fin B → VaccinePolicy K) : (Fin B → ℝ) × (Fin B → ℝ) :=
  algo1EvalBatch (fun V ↦ stochasticPeakObjective p (fun ω ↦ peak ω V))
    (budgetViolation tStart tEnd budget cap grid) batch
theorem seirmEvalBatch_def {K m B : ℕ} {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (peak : Ω → VaccinePolicy K → ℝ) (tStart tEnd : ℝ) (budget : ℝ → ℝ) (cap : Fin K → ℝ → ℝ)
    (grid : Fin m → ℝ) (batch : Fin B → VaccinePolicy K) :
    seirmEvalBatch p peak tStart tEnd budget cap grid batch = algo1EvalBatch
      (fun V ↦ stochasticPeakObjective p (fun ω ↦ peak ω V))
      (budgetViolation tStart tEnd budget cap grid) batch := rfl
@[simp, grind =] theorem seirmEvalBatch_fst {K m B : ℕ} {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (peak : Ω → VaccinePolicy K → ℝ) (tStart tEnd : ℝ) (budget : ℝ → ℝ) (cap : Fin K → ℝ → ℝ)
    (grid : Fin m → ℝ) (batch : Fin B → VaccinePolicy K) (k : Fin B) :
    (seirmEvalBatch p peak tStart tEnd budget cap grid batch).1 k =
      stochasticPeakObjective p (fun ω ↦ peak ω (batch k)) := rfl
@[simp, grind =] theorem seirmEvalBatch_snd {K m B : ℕ} {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (peak : Ω → VaccinePolicy K → ℝ) (tStart tEnd : ℝ) (budget : ℝ → ℝ) (cap : Fin K → ℝ → ℝ)
    (grid : Fin m → ℝ) (batch : Fin B → VaccinePolicy K) (k : Fin B) :
    (seirmEvalBatch p peak tStart tEnd budget cap grid batch).2 k =
      budgetViolation tStart tEnd budget cap grid (batch k) := rfl

/-- Budget-feasible policies receive zero constraint violation in `seirmEvalBatch`. -/
theorem seirmEvalBatch_snd_eq_zero_of_feasible {K m B : ℕ} {Ω : Type*} [Fintype Ω]
    {T tStart tEnd : ℝ} {p : Ω → ℝ} (peak : Ω → VaccinePolicy K → ℝ) {budget : ℝ → ℝ}
    {cap : Fin K → ℝ → ℝ} {grid : Fin m → ℝ} (hgrid : ∀ j, grid j ∈ Icc 0 T)
    (batch : Fin B → VaccinePolicy K) {k : Fin B}
    (hk : IsBudgetFeasiblePolicy T tStart tEnd budget cap (batch k)) :
    (seirmEvalBatch p peak tStart tEnd budget cap grid batch).2 k = 0 := by
  rw [seirmEvalBatch_snd]; exact budgetViolation_eq_zero_of_isBudgetFeasiblePolicy hgrid hk

/-- Update the incumbent best feasible candidate `best` with `cand` when `viol cand = 0`. -/
noncomputable def pickBetterFeasible {α : Type*} (obj viol : α → ℝ)
    (best : Option α) (cand : α) : Option α :=
  if viol cand = 0 then match best with
    | none => some cand | some a => if obj cand < obj a then some cand else some a else best
theorem pickBetterFeasible_def {α : Type*} (obj viol : α → ℝ) (best : Option α) (cand : α) :
    pickBetterFeasible obj viol best cand = if viol cand = 0 then match best with
      | none => some cand | some a => if obj cand < obj a then some cand else some a
      else best := rfl

private lemma pickBetterFeasible_spec {α : Type*} (obj viol : α → ℝ) (best : Option α) (cand : α)
    (h : ∀ a, best = some a → viol a = 0) :
    (∀ b, pickBetterFeasible obj viol best cand = some b → viol b = 0) ∧
      (∀ a, best = some a → ∃ b, pickBetterFeasible obj viol best cand = some b ∧ obj b ≤ obj a) ∧
      (viol cand = 0 → ∃ b, pickBetterFeasible obj viol best cand = some b ∧ obj b ≤ obj cand) := by
  rw [pickBetterFeasible_def]; split_ifs with hv
  · cases best with
    | none =>
      exact ⟨fun _ hb ↦ (by cases hb; exact hv), fun _ ha ↦ (by cases ha),
        fun _ ↦ ⟨cand, rfl, le_rfl⟩⟩
    | some a =>
      dsimp only
      split_ifs with hlt
      · exact ⟨fun _ hb ↦ (by cases hb; exact hv),
          fun _ ha ↦ (by cases ha; exact ⟨cand, rfl, hlt.le⟩), fun _ ↦ ⟨cand, rfl, le_rfl⟩⟩
      · exact ⟨fun _ hb ↦ (by cases hb; exact h a rfl),
          fun _ ha ↦ (by cases ha; exact ⟨a, rfl, le_rfl⟩), fun _ ↦ ⟨a, rfl, not_lt.mp hlt⟩⟩
  · exact ⟨h, fun a ha ↦ ⟨a, ha, le_rfl⟩, fun h0 ↦ absurd h0 hv⟩

/-- Scan a batch of size `B`, updating `best` to the lowest-objective feasible candidate seen. -/
noncomputable def algo1SelectBatch {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (best : Option α) (batch : Fin B → α) : Option α :=
  (List.ofFn batch).foldl (pickBetterFeasible obj viol) best
theorem algo1SelectBatch_def {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (best : Option α) (batch : Fin B → α) : algo1SelectBatch obj viol best batch =
      (List.ofFn batch).foldl (pickBetterFeasible obj viol) best := rfl

private lemma foldl_pickBetter_spec {α : Type*} (obj viol : α → ℝ) (l : List α)
    (best : Option α) (hinv : ∀ a, best = some a → viol a = 0) :
    (∀ b, l.foldl (pickBetterFeasible obj viol) best = some b → viol b = 0) ∧
      (∀ a, best = some a → ∃ b, l.foldl (pickBetterFeasible obj viol) best = some b ∧
        obj b ≤ obj a) ∧
      (∀ c ∈ l, viol c = 0 → ∃ b, l.foldl (pickBetterFeasible obj viol) best = some b ∧
        obj b ≤ obj c) := by
  induction l generalizing best with
  | nil => exact ⟨hinv, fun a ha ↦ ⟨a, ha, le_rfl⟩, fun _ hc _ ↦ by simp at hc⟩
  | cons x xs ih =>
    obtain ⟨hv1, hi1, hc1⟩ := pickBetterFeasible_spec obj viol best x hinv
    obtain ⟨hv2, hi2, hc2⟩ := ih _ hv1
    refine ⟨hv2, fun a ha ↦ ?_, fun c hc hcv ↦ ?_⟩
    · obtain ⟨a', ha', h1⟩ := hi1 a ha; obtain ⟨b, hb, h2⟩ := hi2 a' ha'; exact ⟨b, hb, h2.trans h1⟩
    · rcases List.mem_cons.mp hc with rfl | hmem
      · obtain ⟨a', ha', h1⟩ := hc1 hcv; obtain ⟨b, hb, h2⟩ := hi2 a' ha'
        exact ⟨b, hb, h2.trans h1⟩
      · exact hc2 c hmem hcv

/-- Batch of candidates at iteration `i` of Algorithm 1 (`algo:1`). -/
def algo1Batch {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (update : (Fin B → α) → (Fin B → ℝ) → (Fin B → ℝ) → (Fin B → α))
    (batch₀ : Fin B → α) : ℕ → Fin B → α
  | 0 => batch₀
  | i + 1 => let b := algo1Batch obj viol update batch₀ i
      let e := algo1EvalBatch obj viol b; update b e.1 e.2
@[simp, grind =] theorem algo1Batch_zero {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (update : (Fin B → α) → (Fin B → ℝ) → (Fin B → ℝ) → (Fin B → α)) (batch₀ : Fin B → α) :
    algo1Batch obj viol update batch₀ 0 = batch₀ := rfl
@[simp, grind =] theorem algo1Batch_succ {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (update : (Fin B → α) → (Fin B → ℝ) → (Fin B → ℝ) → (Fin B → α)) (batch₀ : Fin B → α)
    (i : ℕ) : algo1Batch obj viol update batch₀ (i + 1) =
      let b := algo1Batch obj viol update batch₀ i; let e := algo1EvalBatch obj viol b
      update b e.1 e.2 := rfl

/-- Best feasible candidate returned by Algorithm 1 (`algo:1`) over `0, ..., N_opt`. -/
noncomputable def algo1Run {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (update : (Fin B → α) → (Fin B → ℝ) → (Fin B → ℝ) → (Fin B → α))
    (batch₀ : Fin B → α) : ℕ → Option α
  | 0 => algo1SelectBatch obj viol none batch₀
  | i + 1 => algo1SelectBatch obj viol (algo1Run obj viol update batch₀ i)
      (algo1Batch obj viol update batch₀ (i + 1))
@[simp, grind =] theorem algo1Run_zero {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (update : (Fin B → α) → (Fin B → ℝ) → (Fin B → ℝ) → (Fin B → α)) (batch₀ : Fin B → α) :
    algo1Run obj viol update batch₀ 0 = algo1SelectBatch obj viol none batch₀ := rfl
@[simp, grind =] theorem algo1Run_succ {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (update : (Fin B → α) → (Fin B → ℝ) → (Fin B → ℝ) → (Fin B → α)) (batch₀ : Fin B → α)
    (i : ℕ) : algo1Run obj viol update batch₀ (i + 1) =
      algo1SelectBatch obj viol (algo1Run obj viol update batch₀ i)
        (algo1Batch obj viol update batch₀ (i + 1)) := rfl

private lemma algo1Run_invariant {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (update : (Fin B → α) → (Fin B → ℝ) → (Fin B → ℝ) → (Fin B → α))
    (batch₀ : Fin B → α) (N_opt : ℕ) :
    (∀ a, algo1Run obj viol update batch₀ N_opt = some a → viol a = 0) ∧
      ∀ i ≤ N_opt, ∀ k : Fin B, viol (algo1Batch obj viol update batch₀ i k) = 0 →
        ∃ a, algo1Run obj viol update batch₀ N_opt = some a ∧
          obj a ≤ obj (algo1Batch obj viol update batch₀ i k) := by
  induction N_opt with
  | zero =>
    rw [algo1Run_zero, algo1SelectBatch_def]
    obtain ⟨hv, _, hc⟩ := foldl_pickBetter_spec obj viol (List.ofFn batch₀) none (by simp)
    exact ⟨hv, fun i hi k hk ↦ by obtain rfl := Nat.eq_zero_of_le_zero hi; exact hc _ (by simp) hk⟩
  | succ n ih =>
    rw [algo1Run_succ, algo1SelectBatch_def]
    obtain ⟨hv, hi', hc⟩ := foldl_pickBetter_spec obj viol
      (List.ofFn (algo1Batch obj viol update batch₀ (n + 1)))
      (algo1Run obj viol update batch₀ n) ih.1
    refine ⟨hv, fun i hi k hk ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · obtain ⟨a', ha', h1⟩ := ih.2 i (Nat.lt_succ_iff.mp hlt) k hk
      obtain ⟨a, ha, h2⟩ := hi' a' ha'; exact ⟨a, ha, h2.trans h1⟩
    · exact hc _ (List.mem_ofFn.mpr ⟨k, rfl⟩) hk

/-- Monotonicity of `algo1Run` across iterations `i ≤ j`. -/
theorem algo1Run_obj_antitone {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (update : (Fin B → α) → (Fin B → ℝ) → (Fin B → ℝ) → (Fin B → α)) (batch₀ : Fin B → α)
    {i j : ℕ} (hij : i ≤ j) {aᵢ : α} (hi : algo1Run obj viol update batch₀ i = some aᵢ) :
    ∃ aⱼ, algo1Run obj viol update batch₀ j = some aⱼ ∧ viol aⱼ = 0 ∧ obj aⱼ ≤ obj aᵢ := by
  induction hij with
  | refl => exact ⟨aᵢ, hi, (algo1Run_invariant _ _ _ _ _).1 _ hi, le_rfl⟩
  | @step m _ ih =>
    obtain ⟨a', ha', _, h1⟩ := ih; rw [algo1Run_succ, algo1SelectBatch_def]
    obtain ⟨hv, hi', _⟩ := foldl_pickBetter_spec obj viol
      (List.ofFn (algo1Batch obj viol update batch₀ (m + 1)))
      (algo1Run obj viol update batch₀ m) (algo1Run_invariant obj viol update batch₀ m).1
    obtain ⟨a'', ha'', h2⟩ := hi' a' ha'; exact ⟨a'', ha'', hv a'' ha'', h2.trans h1⟩

/-- If any batch `i ≤ N_opt` contains a feasible candidate, `algo1Run` returns `some aStar`
with `viol aStar = 0`. -/
theorem algo1Run_returns_some_of_exists_feasible {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (update : (Fin B → α) → (Fin B → ℝ) → (Fin B → ℝ) → (Fin B → α)) (batch₀ : Fin B → α)
    (N_opt : ℕ) (hex : ∃ i ≤ N_opt, ∃ k : Fin B, viol (algo1Batch obj viol update batch₀ i k) = 0) :
    ∃ aStar, algo1Run obj viol update batch₀ N_opt = some aStar ∧ viol aStar = 0 := by
  obtain ⟨i, hi, k, hk⟩ := hex; obtain ⟨hv, hle⟩ := algo1Run_invariant obj viol update batch₀ N_opt
  obtain ⟨a, ha, _⟩ := hle i hi k hk; exact ⟨a, ha, hv a ha⟩

/-- Any candidate `aStar` returned by `algo1Run` is feasible and achieves objective at most
every feasible candidate seen across iterations `0 ≤ i ≤ N_opt`. -/
theorem algo1Run_obj_le_all_seen {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (update : (Fin B → α) → (Fin B → ℝ) → (Fin B → ℝ) → (Fin B → α)) (batch₀ : Fin B → α)
    (N_opt : ℕ) {aStar : α} (hrun : algo1Run obj viol update batch₀ N_opt = some aStar) :
    viol aStar = 0 ∧ ∀ i ≤ N_opt, ∀ k : Fin B, viol (algo1Batch obj viol update batch₀ i k) = 0 →
        obj aStar ≤ obj (algo1Batch obj viol update batch₀ i k) := by
  obtain ⟨hv, hle⟩ := algo1Run_invariant obj viol update batch₀ N_opt
  refine ⟨hv aStar hrun, fun i hi k hk ↦ ?_⟩
  obtain ⟨a', ha', hobj⟩ := hle i hi k hk; rw [hrun] at ha'; cases ha'; exact hobj

/-- Deb's feasibility-first total preorder comparator on `α`. -/
noncomputable def debRankLE {α : Type*} (obj viol : α → ℝ) (a b : α) : Bool :=
  if viol a = 0 then if viol b = 0 then decide (obj a ≤ obj b) else true
  else if viol b = 0 then false else decide (viol a ≤ viol b)
theorem debRankLE_def {α : Type*} (obj viol : α → ℝ) (a b : α) : debRankLE obj viol a b =
    if viol a = 0 then if viol b = 0 then decide (obj a ≤ obj b) else true
    else if viol b = 0 then false else decide (viol a ≤ viol b) := rfl

private lemma debRankLE_total {α : Type*} (obj viol : α → ℝ) (a b : α) :
    debRankLE obj viol a b = true ∨ debRankLE obj viol b a = true := by
  rw [debRankLE_def, debRankLE_def]; by_cases ha : viol a = 0 <;> by_cases hb : viol b = 0 <;>
    simp only [ha, hb, ↓reduceIte, decide_eq_true_eq, true_or, or_true]
  · exact le_total (obj a) (obj b)
  · exact le_total (viol a) (viol b)

private lemma debRankLE_trans {α : Type*} (obj viol : α → ℝ) (a b c : α)
    (hab : debRankLE obj viol a b = true) (hbc : debRankLE obj viol b c = true) :
    debRankLE obj viol a c = true := by
  rw [debRankLE_def] at hab hbc ⊢
  by_cases ha : viol a = 0 <;> by_cases hb : viol b = 0 <;> by_cases hc : viol c = 0 <;>
    simp only [ha, hb, hc, ↓reduceIte, decide_eq_true_eq, Bool.false_eq_true] at hab hbc ⊢ <;>
    exact hab.trans hbc

/-- Elitist GA selection merging parent and child batches of size `B`, sorting by `debRankLE`. -/
noncomputable def elitistCombine {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (parent child : Fin B → α) : Fin B → α :=
  let merged := (List.ofFn parent ++ List.ofFn child).mergeSort (debRankLE obj viol)
  fun k ↦ merged[k.1]'(by simp [merged, List.length_mergeSort, List.length_ofFn]; omega)
theorem elitistCombine_def {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (parent child : Fin B → α) (k : Fin B) : elitistCombine obj viol parent child k =
      ((List.ofFn parent ++ List.ofFn child).mergeSort (debRankLE obj viol))[k.1]'(by
        simp [List.length_mergeSort, List.length_ofFn]; omega) := rfl

/-- **Elitist GA soundness**: when `0 < B` and `parent` or `child` has a feasible individual,
slot `0` of `elitistCombine` is feasible with objective at most all feasible candidates in both. -/
theorem elitistCombine_preserves_best_feasible {α : Type*} {B : ℕ} (hB : 0 < B)
    (obj viol : α → ℝ) (parent child : Fin B → α)
    (hex : (∃ k, viol (parent k) = 0) ∨ (∃ k, viol (child k) = 0)) :
    let a₀ := elitistCombine obj viol parent child ⟨0, hB⟩
    ((∃ k, a₀ = parent k) ∨ (∃ k, a₀ = child k)) ∧ viol a₀ = 0 ∧
      (∀ k, viol (parent k) = 0 → obj a₀ ≤ obj (parent k)) ∧
      (∀ k, viol (child k) = 0 → obj a₀ ≤ obj (child k)) := by
  let L := List.ofFn parent ++ List.ofFn child; let merged := L.mergeSort (debRankLE obj viol)
  have hlen : merged.length = B + B := by simp [merged, L, List.length_mergeSort, List.length_ofFn]
  have hpw := List.pairwise_mergeSort (debRankLE_trans obj viol)
    (fun a b ↦ Bool.or_eq_true _ _ |>.mpr (debRankLE_total obj viol a b)) L
  have h0_lt : 0 < merged.length := by omega
  let a₀ := merged[0]'h0_lt
  change ((∃ k, a₀ = parent k) ∨ (∃ k, a₀ = child k)) ∧ viol a₀ = 0 ∧
    (∀ k, viol (parent k) = 0 → obj a₀ ≤ obj (parent k)) ∧
    (∀ k, viol (child k) = 0 → obj a₀ ≤ obj (child k))
  have hsrc : (∃ k, a₀ = parent k) ∨ (∃ k, a₀ = child k) := by
    simpa [L, List.mem_append, List.mem_ofFn, eq_comm] using
      ((List.mem_mergeSort (le := debRankLE obj viol)).mp (List.getElem_mem h0_lt))
  have hle_all : ∀ x ∈ L, debRankLE obj viol a₀ x = true := fun x hx ↦ by
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp
      ((List.mem_mergeSort (le := debRankLE obj viol)).mpr hx)
    rw [← hget]; rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · rw [show merged[0]'hidx = a₀ from rfl, debRankLE_def]; by_cases h0 : viol a₀ = 0 <;> simp [h0]
    · exact List.pairwise_iff_getElem.mp hpw 0 idx h0_lt hidx hpos
  have ha₀_feas : viol a₀ = 0 := by
    rcases hex with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
      [have hle := hle_all (parent k) (by simp [L, List.mem_ofFn]);
       have hle := hle_all (child k) (by simp [L, List.mem_ofFn])] <;>
      · rw [debRankLE_def] at hle; by_contra hne; simp [hne, hk] at hle
  refine ⟨hsrc, ha₀_feas, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simpa [debRankLE_def, ha₀_feas, hk] using hle_all (parent k) (by simp [L, List.mem_ofFn])
  · simpa [debRankLE_def, ha₀_feas, hk] using hle_all (child k) (by simp [L, List.mem_ofFn])

/-- Algorithm 1 heuristic update combining parent and mutated child batch via `elitistCombine`. -/
noncomputable def elitistGAUpdate {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (mutate : (Fin B → α) → (Fin B → ℝ) → (Fin B → ℝ) → (Fin B → α)) :
    (Fin B → α) → (Fin B → ℝ) → (Fin B → ℝ) → (Fin B → α) :=
  fun parent fObj C ↦ elitistCombine obj viol parent (mutate parent fObj C)
theorem elitistGAUpdate_def {α : Type*} {B : ℕ} (obj viol : α → ℝ)
    (mutate : (Fin B → α) → (Fin B → ℝ) → (Fin B → ℝ) → (Fin B → α))
    (parent : Fin B → α) (fObj C : Fin B → ℝ) : elitistGAUpdate obj viol mutate parent fObj C =
      elitistCombine obj viol parent (mutate parent fObj C) := rfl

/-- End-to-end soundness of Algorithm 1 with `elitistGAUpdate`. -/
theorem elitistGA_algo1Run_sound {α : Type*} {B : ℕ} (hB : 0 < B) (obj viol : α → ℝ)
    (mutate : (Fin B → α) → (Fin B → ℝ) → (Fin B → ℝ) → (Fin B → α))
    (batch₀ : Fin B → α) (k₀ : Fin B) (hk₀ : viol (batch₀ k₀) = 0) (N_opt : ℕ) :
    let upd := elitistGAUpdate obj viol mutate
    (∀ i, ∃ k, viol (algo1Batch obj viol upd batch₀ i k) = 0) ∧
      (∀ i, 1 ≤ i → viol (algo1Batch obj viol upd batch₀ i ⟨0, hB⟩) = 0 ∧
        obj (algo1Batch obj viol upd batch₀ (i + 1) ⟨0, hB⟩) ≤
          obj (algo1Batch obj viol upd batch₀ i ⟨0, hB⟩)) ∧
      obj (algo1Batch obj viol upd batch₀ 1 ⟨0, hB⟩) ≤ obj (batch₀ k₀) ∧
      ∃ aStar, algo1Run obj viol upd batch₀ N_opt = some aStar ∧
        viol aStar = 0 ∧ obj aStar ≤ obj (batch₀ k₀) := by
  intro upd
  have hstep (j : ℕ) (hj : ∃ k, viol (algo1Batch obj viol upd batch₀ j k) = 0) :
      viol (algo1Batch obj viol upd batch₀ (j + 1) ⟨0, hB⟩) = 0 ∧
        ∀ k, viol (algo1Batch obj viol upd batch₀ j k) = 0 →
          obj (algo1Batch obj viol upd batch₀ (j + 1) ⟨0, hB⟩) ≤
            obj (algo1Batch obj viol upd batch₀ j k) := by
    let p := algo1Batch obj viol upd batch₀ j; let e := algo1EvalBatch obj viol p
    obtain ⟨_, hf, hle, _⟩ := elitistCombine_preserves_best_feasible hB obj viol p
      (mutate p e.1 e.2) (Or.inl hj)
    exact ⟨hf, hle⟩
  have hinv : ∀ i, ∃ k, viol (algo1Batch obj viol upd batch₀ i k) = 0 := fun i ↦ by
    induction i with
    | zero => exact ⟨k₀, hk₀⟩
    | succ i ih => exact ⟨⟨0, hB⟩, (hstep i ih).1⟩
  have hslot0 : ∀ i, 1 ≤ i → viol (algo1Batch obj viol upd batch₀ i ⟨0, hB⟩) = 0 ∧
      obj (algo1Batch obj viol upd batch₀ (i + 1) ⟨0, hB⟩) ≤
        obj (algo1Batch obj viol upd batch₀ i ⟨0, hB⟩) := fun i hi ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi)
    have hf := (hstep j (hinv j)).1
    exact ⟨hf, (hstep (j + 1) ⟨⟨0, hB⟩, hf⟩).2 ⟨0, hB⟩ hf⟩
  obtain ⟨aStar, haStar, hfeas⟩ := algo1Run_returns_some_of_exists_feasible obj viol upd
    batch₀ N_opt ⟨0, Nat.zero_le _, k₀, hk₀⟩
  exact ⟨hinv, hslot0, (hstep 0 ⟨k₀, hk₀⟩).2 k₀ hk₀, aStar, haStar, hfeas,
    (algo1Run_obj_le_all_seen obj viol upd batch₀ N_opt haStar).2 0 (Nat.zero_le _) k₀ hk₀⟩

/-- Concrete non-vacuity witness for `algo1Run` on `VaccinePolicy 1` initialized with
`noVaccinePolicy 1`. -/
theorem algo1Run_seirm_nonvacuous_witness {m : ℕ} {Ω : Type*} [Fintype Ω]
    {T tStart tEnd : ℝ} {p : Ω → ℝ} (peak : Ω → VaccinePolicy 1 → ℝ)
    {budget : ℝ → ℝ} {cap : Fin 1 → ℝ → ℝ} (hB : ∀ t ∈ Icc tStart tEnd, 0 ≤ budget t)
    (hU : ∀ k, ∀ t ∈ Icc tStart tEnd, 0 ≤ cap k t) {grid : Fin m → ℝ}
    (hgrid : ∀ j, grid j ∈ Icc 0 T)
    (mutate : (Fin 1 → VaccinePolicy 1) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → VaccinePolicy 1))
    (N_opt : ℕ) :
    let obj : VaccinePolicy 1 → ℝ := fun V ↦ stochasticPeakObjective p (fun ω ↦ peak ω V)
    let viol : VaccinePolicy 1 → ℝ := budgetViolation tStart tEnd budget cap grid
    let batch₀ : Fin 1 → VaccinePolicy 1 := fun _ ↦ noVaccinePolicy 1
    (seirmEvalBatch p peak tStart tEnd budget cap grid batch₀).2 0 = 0 ∧
      ∃ VStar, algo1Run obj viol (elitistGAUpdate obj viol mutate) batch₀ N_opt = some VStar ∧
        viol VStar = 0 ∧ obj VStar ≤ obj (noVaccinePolicy 1) := by
  intro obj viol batch₀
  have hfeas0 := isBudgetFeasiblePolicy_noVaccinePolicy (T := T) hB hU
  obtain ⟨-, -, -, VStar, hrun, hfeas, hle⟩ := elitistGA_algo1Run_sound (B := 1) zero_lt_one
    obj viol mutate batch₀ 0 (budgetViolation_eq_zero_of_isBudgetFeasiblePolicy hgrid hfeas0) N_opt
  exact ⟨seirmEvalBatch_snd_eq_zero_of_feasible peak hgrid batch₀ hfeas0, VStar, hrun, hfeas, hle⟩

end Algorithm1

end Papers.arxiv_2307_00032
