module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Qiang Zhao, "The Linear Stability and
   Basic Reproduction Numbers for Autonomous FDEs", arXiv:2302.12613,
   https://arxiv.org/abs/2302.12613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12613.TickSystem

/-!
# Lyapunov Functional and Theorem 4.1(i) for the Black-Legged Tick Population FDE

Formalization of solution-map subhomogeneity and **Theorem 4.1(i)** for the
spatially homogeneous black-legged tick FDE `\eqref{ApplE1}` in Section 4 of Xiao-Qiang Zhao,
*The Linear Stability and Basic Reproduction Numbers for Autonomous FDEs* (`arXiv:2302.12613v1`),
under standard Lean axioms.

## Main declarations

* `tickSol_subhomogeneous`, `historyMap_tickSol_subhomogeneous`: subhomogeneity of the nonlinear
  solution map $s \cdot \Phi_t(\phi) \le \Phi_t(s \cdot \phi)$ on $C_+$ for $s \in [0, 1]$.
* `superVec`, `lyapWeights`, `tickLyap`: explicit positive eigenvector and delayed Lyapunov
  functional $W(u_t)$ with $W'(t) \le -(d_1 + r_1) u_0(t)^2 / (h + M_L)$ when $\mathcal{R}_0 \le 1$.
* `theorem4_1_i`: **Theorem 4.1(i)** ($\mathcal{R}_0 \le 1 \implies 0$ is Lyapunov stable and
  globally attractive in $C_+ = C([-\tau, 0], \mathbb{R}^4_+)$).
* `exists_tickSystem_R0_le_one`: concrete subthreshold witness with $0 < \mathcal{R}_0 < 1$ and
  global attractivity of $0$ on $C_+$.

## Source correspondence

* `main.tex`, Section 4 (lines 668–680): solution-map
  subhomogeneity and Theorem 4.1(i).

## Formalization notes

See `Papers/arxiv_2302_12613/TickThreshold.lean` and `Papers/arxiv_2302_12613/README.md` for the
counterexample and sharp repaired domain for Theorem 4.1(ii).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2302_12613

namespace BlackLeggedTickSystem

/-! ### Asymptotic ODE cascade and Barbălat's lemma -/

section AnalyticHelpers

private lemma tendsto_of_integrating_factor {y f : ℝ → ℝ} {c L_f : ℝ} (hc : 0 < c)
    (hy : ContinuousOn y (Ici 0)) (hf : ContinuousOn f (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt y (f t - c * y t) (Ici 0) t)
    (hlim : Tendsto f atTop (𝓝 L_f)) :
    Tendsto y atTop (𝓝 (L_f / c)) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨a₀, ha₀⟩ := hlim (c * ε / 3) (by positivity)
  set a : ℝ := max a₀ 0
  have ha_nn : 0 ≤ a := le_max_right a₀ 0
  have ha_ge : a₀ ≤ a := le_max_left a₀ 0
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-c * (t - a)) * |y a - L_f / c|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -c * (t - a)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp
        ((tendsto_id.atTop_add (tendsto_const_nhds (x := -a))).const_mul_atTop hc)).congr
        fun t ↦ by dsimp only [Function.comp_apply, id_eq]; ring
    simpa only [Function.comp_apply, zero_mul] using
      (Real.tendsto_exp_atBot.comp h1).mul_const |y a - L_f / c|
  obtain ⟨t₀, ht₀⟩ := Metric.tendsto_atTop.mp hexp_lim (ε / 3) (by positivity)
  refine ⟨max a t₀, fun t ht ↦ ?_⟩
  have hta : a ≤ t := (le_max_left a t₀).trans ht
  have htt₀ : t₀ ≤ t := (le_max_right a t₀).trans ht
  have hIcc : Icc a t ⊆ Ici 0 := fun s hs ↦ ha_nn.trans hs.1
  have hy_sub_c : ContinuousOn (fun s ↦ y s - L_f / c) (Icc a t) :=
    (hy.mono hIcc).sub continuousOn_const
  have hf_sub_c : ContinuousOn (fun s ↦ f s - L_f) (Icc a t) :=
    (hf.mono hIcc).sub continuousOn_const
  have hderiv_sub : ∀ s ∈ Icc a t,
      HasDerivWithinAt (fun r ↦ y r - L_f / c) ((f s - L_f) - c * (y s - L_f / c)) (Ici 0) s :=
    fun s hs ↦ by
      have h1 := (hderiv s (ha_nn.trans hs.1)).sub (hasDerivWithinAt_const s (Ici 0) (L_f / c))
      refine h1.congr_deriv ?_
      field_simp [hc.ne']
      ring
  have heq := integrating_factor_eq ha_nn hta hy_sub_c hf_sub_c hderiv_sub
  rw [Real.dist_eq, heq]
  have hterm1 : |Real.exp (-c * (t - a)) * (y a - L_f / c)| < ε / 3 := by
    have h := ht₀ t htt₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))] at h
    rwa [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hint_norm : |∫ s in a..t, Real.exp (-c * (t - s)) * (f s - L_f)| ≤
      (c * ε / 3) * (1 / c) := by
    have hint1 : IntervalIntegrable (fun s ↦ Real.exp (-c * (t - s)) * (f s - L_f))
        volume a t :=
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
          hf_sub_c).intervalIntegrable_of_Icc hta
    have hint2 : IntervalIntegrable (fun s ↦ Real.exp (-c * (t - s)) * (c * ε / 3))
        volume a t :=
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
          continuousOn_const).intervalIntegrable_of_Icc hta
    have hmono : ∫ s in a..t, ‖Real.exp (-c * (t - s)) * (f s - L_f)‖ ≤
        ∫ s in a..t, Real.exp (-c * (t - s)) * (c * ε / 3) := by
      refine intervalIntegral.integral_mono_on hta hint1.norm hint2 fun s hs ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hfs : |f s - L_f| ≤ c * ε / 3 := by
        simpa [Real.dist_eq] using (ha₀ s (ha_ge.trans hs.1)).le
      exact mul_le_mul_of_nonneg_left hfs (Real.exp_nonneg _)
    have hcomp : ∫ s in a..t, Real.exp (-c * (t - s)) * (c * ε / 3) =
        (c * ε / 3) * ((1 - Real.exp (-c * (t - a))) / c) := by
      rw [intervalIntegral.integral_mul_const, mul_comm]
      congr 1
      have hsub := intervalIntegral.integral_comp_sub_left (fun r ↦ Real.exp (-c * r)) t
        (a := a) (b := t)
      rw [sub_self] at hsub
      rw [hsub, intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hc.ne'),
        integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
      field_simp [hc.ne']; ring
    have hpos_int : (1 - Real.exp (-c * (t - a))) / c ≤ 1 / c :=
      div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_nonneg _)) hc.le
    calc |∫ s in a..t, Real.exp (-c * (t - s)) * (f s - L_f)|
        ≤ ∫ s in a..t, ‖Real.exp (-c * (t - s)) * (f s - L_f)‖ := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_integral_norm hta
      _ ≤ (c * ε / 3) * ((1 - Real.exp (-c * (t - a))) / c) := hmono.trans_eq hcomp
      _ ≤ (c * ε / 3) * (1 / c) := mul_le_mul_of_nonneg_left hpos_int (by positivity)
  have hterm2 : |∫ s in a..t, Real.exp (-c * (t - s)) * (f s - L_f)| ≤ ε / 3 := by
    refine hint_norm.trans_eq ?_
    field_simp [hc.ne']
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma barbalat_sq_of_lipschitz {u : ℝ → ℝ} {C K : ℝ} (_hC : 0 ≤ C) (hK : 0 ≤ K)
    (hu_nn : ∀ t ≥ 0, 0 ≤ u t) (hu_cont : ContinuousOn u (Ici 0))
    (hu_lip : ∀ s t : ℝ, 0 ≤ t → t ≤ s → |u s - u t| ≤ K * (s - t))
    (hint_le : ∀ T ≥ 0, ∫ t in 0..T, u t ^ 2 ≤ C) :
    Tendsto u atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hε_prop⟩ := hnot
  set δ : ℝ := min (ε / (2 * (K + 1))) 1
  have hδ : 0 < δ := lt_min (div_pos hε (by positivity)) zero_lt_one
  have hδ_le : K * δ ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * (K + 1)) := min_le_left _ _
    have h2 : K * δ ≤ K * (ε / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h1 hK
    have h3 : K * (ε / (2 * (K + 1))) ≤ (K + 1) * (ε / (2 * (K + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : (K + 1) * (ε / (2 * (K + 1))) = ε / 2 := by field_simp [(by linarith : K + 1 ≠ 0)]
    linarith
  have hex_seq : ∃ seq : ℕ → ℝ, (∀ n, 0 ≤ seq n ∧ ε ≤ u (seq n)) ∧
      ∀ n, seq n + δ + 1 ≤ seq (n + 1) := by
    have hstep : ∀ B : ℝ, ∃ t ≥ max B 0, ε ≤ u t := fun B ↦ by
      obtain ⟨t, ht1, ht2⟩ := hε_prop (max B 0)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn t ((le_max_right B 0).trans ht1))] at ht2
      exact ⟨t, ht1, ht2⟩
    choose next hnext1 hnext2 using hstep
    let seq : ℕ → ℝ := Nat.rec (next 0) (fun _ prev ↦ next (prev + δ + 1))
    refine ⟨seq, fun n ↦ ?_, fun n ↦ ?_⟩
    · induction n with
      | zero => exact ⟨(le_max_right 0 0).trans (hnext1 0), hnext2 0⟩
      | succ n _ =>
        exact ⟨(le_max_right _ 0).trans (hnext1 _), hnext2 _⟩
    · exact (le_max_left _ 0).trans (hnext1 (seq n + δ + 1))
  obtain ⟨seq, hseq_prop, hseq_step⟩ := hex_seq
  have hseq_mono : ∀ n, seq n ≤ seq (n + 1) := fun n ↦ by linarith [hseq_step n, hδ]
  have hseq_le : ∀ {m n}, m ≤ n → seq m ≤ seq n := fun {m n} hmn ↦
    monotone_nat_of_le_succ hseq_mono hmn
  set M : ℕ := Nat.floor (C / (δ * (ε / 2) ^ 2)) + 1
  have hM_gt : C < (M : ℝ) * (δ * (ε / 2) ^ 2) := by
    have hpos : 0 < δ * (ε / 2) ^ 2 := by positivity
    dsimp only [M]
    push_cast
    exact (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
  set T : ℝ := seq M + δ
  have hT_nn : 0 ≤ T := by linarith [(hseq_prop M).1, hδ]
  have hu2_cont : ContinuousOn (fun t ↦ u t ^ 2) (Icc 0 T) :=
    (hu_cont.mono Icc_subset_Ici_self).pow 2
  have hsum_le : ∑ j ∈ Finset.range M, ∫ t in seq j..(seq j + δ), u t ^ 2 ≤
      ∫ t in 0..T, u t ^ 2 := by
    have hstep_sum : ∀ m ≤ M, ∑ j ∈ Finset.range m, ∫ t in seq j..(seq j + δ), u t ^ 2 ≤
        ∫ t in 0..(seq m), u t ^ 2 := by
      intro m hm
      induction m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact intervalIntegral.integral_nonneg (hseq_prop 0).1 fun _ _ ↦ sq_nonneg _
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hm' : m ≤ M := Nat.le_of_succ_le hm
        have h1 := ih hm'
        have hsplit1 : (∫ t in 0..(seq m), u t ^ 2) +
            ∫ t in (seq m)..(seq m + δ), u t ^ 2 = ∫ t in 0..(seq m + δ), u t ^ 2 :=
          intervalIntegral.integral_add_adjacent_intervals
            ((hu2_cont.mono (uIcc_of_le (hseq_prop m).1 ▸
              Icc_subset_Icc_right (by linarith [hseq_le hm', hδ]))).intervalIntegrable)
            ((hu2_cont.mono (uIcc_of_le (by linarith : seq m ≤ seq m + δ) ▸
              Icc_subset_Icc (hseq_prop m).1
                (by linarith [hseq_le hm', hδ]))).intervalIntegrable)
        have hsplit2 : (∫ t in 0..(seq m + δ), u t ^ 2) +
            ∫ t in (seq m + δ)..(seq (m + 1)), u t ^ 2 =
            ∫ t in 0..(seq (m + 1)), u t ^ 2 :=
          intervalIntegral.integral_add_adjacent_intervals
            ((hu2_cont.mono (uIcc_of_le (by linarith [(hseq_prop m).1, hδ] : 0 ≤ seq m + δ) ▸
              Icc_subset_Icc_right (by linarith [hseq_le hm', hδ]))).intervalIntegrable)
            ((hu2_cont.mono (uIcc_of_le (by linarith [hseq_step m] : seq m + δ ≤ seq (m + 1)) ▸
              Icc_subset_Icc (by linarith [(hseq_prop m).1, hδ])
                (by linarith [hseq_le hm, hδ]))).intervalIntegrable)
        have hnn : 0 ≤ ∫ t in (seq m + δ)..(seq (m + 1)), u t ^ 2 :=
          intervalIntegral.integral_nonneg (by linarith [hseq_step m]) fun _ _ ↦ sq_nonneg _
        linarith
    have hM := hstep_sum M le_rfl
    have htail : ∫ t in (seq M)..(seq M + δ), u t ^ 2 ≥ 0 :=
      intervalIntegral.integral_nonneg (by linarith [hδ]) fun _ _ ↦ sq_nonneg _
    have hsplit : (∫ t in 0..(seq M), u t ^ 2) + ∫ t in (seq M)..(seq M + δ), u t ^ 2 =
        ∫ t in 0..T, u t ^ 2 :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hu2_cont.mono (uIcc_of_le (hseq_prop M).1 ▸
          Icc_subset_Icc_right (by linarith [hδ]))).intervalIntegrable)
        ((hu2_cont.mono (uIcc_of_le (by linarith [hδ] : seq M ≤ T) ▸
          Icc_subset_Icc (hseq_prop M).1 le_rfl)).intervalIntegrable)
    linarith
  have hterm_ge : ∀ j ∈ Finset.range M, δ * (ε / 2) ^ 2 ≤
      ∫ t in seq j..(seq j + δ), u t ^ 2 := fun j hj ↦ by
    have hjM : j ≤ M := (Finset.mem_range.mp hj).le
    have hint_j : IntervalIntegrable (fun t ↦ u t ^ 2) volume (seq j) (seq j + δ) :=
      (hu2_cont.mono (uIcc_of_le (by linarith [hδ] : seq j ≤ seq j + δ) ▸
        Icc_subset_Icc (hseq_prop j).1 (by linarith [hseq_le hjM, hδ]))).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on (by linarith [hδ] : seq j ≤ seq j + δ)
      (intervalIntegrable_const (c := (ε / 2) ^ 2)) hint_j fun t ht ↦ by
        have hdiff := hu_lip t (seq j) (hseq_prop j).1 ht.1
        have hlow : u (seq j) - K * (t - seq j) ≤ u t := by linarith [(abs_le.mp hdiff).1]
        have hkd : K * (t - seq j) ≤ K * δ := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK
        have hu_ge : ε / 2 ≤ u t := by linarith [(hseq_prop j).2]
        have hε2 : 0 ≤ ε / 2 := by positivity
        nlinarith [hu_ge, hε2]
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have hsum_ge : (M : ℝ) * (δ * (ε / 2) ^ 2) ≤
      ∑ j ∈ Finset.range M, ∫ t in seq j..(seq j + δ), u t ^ 2 := by
    calc (M : ℝ) * (δ * (ε / 2) ^ 2) = ∑ _j ∈ Finset.range M, δ * (ε / 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range M, ∫ t in seq j..(seq j + δ), u t ^ 2 := Finset.sum_le_sum hterm_ge
  linarith [hint_le T hT_nn]

end AnalyticHelpers

/-! ### Solution-map subhomogeneity on `C_+` (`main.tex` lines 668–669) -/

section Subhomogeneity

variable (p : BlackLeggedTickSystem)

/-- **Subhomogeneity of the nonlinear tick solution on `C_+`**: for `ϕ ∈ C_+` and `s ∈ [0, 1]`,
`s • p.tickSol ϕ t ≤ p.tickSol (s • ϕ) t` for all `t ≥ -p.τ`. -/
theorem tickSol_subhomogeneous {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ t ≥ -p.τ, s • p.tickSol ϕ t ≤ p.tickSol (s • ϕ) t := by
  have hsϕ : 0 ≤ s • ϕ := fun θ i ↦ mul_nonneg hs0 (hϕ θ i)
  have hs_sol := p.isTickSol_tickSol hϕ
  have hsv_sol := p.isTickSol_tickSol hsϕ
  have hnn := p.tickSol_nonneg hϕ
  have hsv_nn := p.tickSol_nonneg hsϕ
  refine p.tick_subsol_le_supersol
    (u := fun t ↦ s • p.tickSol ϕ t) (v := p.tickSol (s • ϕ))
    (du := fun t ↦ s • p.tickRhs (ODE.historySegment (p.tickSol ϕ) t))
    (dv := fun t ↦ p.tickRhs (ODE.historySegment (p.tickSol (s • ϕ)) t))
    (hs_sol.continuousOn.const_smul s) hsv_sol.continuousOn
    ((p.continuousOn_tickRhs_historySegment hs_sol.continuousOn fun t ht ↦ hnn t ht 0).const_smul s)
    (p.continuousOn_tickRhs_historySegment hsv_sol.continuousOn fun t ht ↦ hsv_nn t ht 0)
    (fun θ hθ ↦ by
      rw [hs_sol.eqOn hθ, hsv_sol.eqOn hθ]
      dsimp only
      rw [projIcc_of_mem (neg_nonpos.mpr p.τ_nonneg) hθ]
      exact le_rfl)
    (fun t ht ↦ mul_nonneg hs0 (hnn t ht 0))
    (fun t ht ↦ hsv_nn t ht 0)
    (fun t ht i ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivWithinAt t (hs_sol.hasDerivWithinAt t ht)).const_mul s)
    (fun t ht i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivWithinAt t (hsv_sol.hasDerivWithinAt t ht))
    (fun t ht i ↦ by
      rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
        rfl | rfl | rfl | rfl
      · simp only [Pi.smul_apply, smul_eq_mul, tickRhs_apply_zero, ODE.historySegment_apply,
          add_zero]
        exact le_of_eq (by ring)
      · simp only [Pi.smul_apply, smul_eq_mul, tickRhs_apply_one, ODE.historySegment_apply,
          add_zero]
        have h0_nn : 0 ≤ p.tickSol ϕ t 0 := hnn t (by linarith [ht, p.τ_nonneg]) 0
        have hgsub := p.g_subhomogeneous_of_mem_Icc h0_nn hs0 hs1
        nlinarith [p.hr₁.le]
      · simp only [Pi.smul_apply, smul_eq_mul, tickRhs_apply_two, ODE.historySegment_apply,
          add_zero]
        exact le_of_eq (by ring)
      · simp only [Pi.smul_apply, smul_eq_mul, tickRhs_apply_three, ODE.historySegment_apply,
          add_zero]
        exact le_of_eq (by ring))
    (fun _ _ ↦ le_rfl)

/-- **Subhomogeneity of the nonlinear tick solution semiflow `historyMap`**: for `ϕ ∈ C_+`,
`s ∈ [0, 1]`, and `t ≥ 0`, `s • Φ_t(ϕ) ≤ Φ_t(s • ϕ)` in `C([-τ, 0], ℝ⁴)`. -/
theorem historyMap_tickSol_subhomogeneous {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    s • historyMap (p.tickSol ϕ)
        (Continuous.continuousOn (s := Ici (-p.τ)) (p.continuous_tickSol ϕ)) t ht ≤
      historyMap (p.tickSol (s • ϕ))
        (Continuous.continuousOn (s := Ici (-p.τ)) (p.continuous_tickSol (s • ϕ))) t ht :=
  fun θ i ↦ p.tickSol_subhomogeneous hϕ hs0 hs1 (t + θ.1) (by linarith [ht, θ.2.1]) i

end Subhomogeneity

/-! ### Theorem 4.1(i): Global asymptotic stability of `0` in `C_+` for `R0 ≤ 1` -/

section Theorem41i

variable (p : BlackLeggedTickSystem)

/-- Explicit positive right eigenvector / supersolution vector `v*` satisfying
`(p.tickF - p.tickV) (constHistory _ _ v*) = ((p.d₁ + p.r₁) * (p.R0 - 1), 0, 0, 0)`. -/
def superVec : Fin 4 → ℝ :=
  let v₁ : ℝ := 1
  let v₂ : ℝ := (p.r₁ * p.gDerivZero) / (p.d₂ + p.r₂)
  let v₃ : ℝ := (p.r₂ / (p.d₃ + p.r₃)) * v₂
  let v₄ : ℝ := ((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) / (p.d₄ + p.r₄)) * v₃
  ![v₁, v₂, v₃, v₄]

@[simp, grind =]
theorem superVec_apply_zero : p.superVec 0 = 1 := rfl

@[simp, grind =]
theorem superVec_apply_one : p.superVec 1 = (p.r₁ * p.gDerivZero) / (p.d₂ + p.r₂) := rfl

@[simp, grind =]
theorem superVec_apply_two : p.superVec 2 = (p.r₂ / (p.d₃ + p.r₃)) * p.superVec 1 := rfl

@[simp, grind =]
theorem superVec_apply_three :
    p.superVec 3 = ((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) / (p.d₄ + p.r₄)) * p.superVec 2 := rfl

theorem superVec_pos : ∀ i : Fin 4, 0 < p.superVec i := fun i ↦ by
  have hr₁ := p.hr₁; have hr₂ := p.hr₂; have hr₃ := p.hr₃; have hg := p.gDerivZero_pos
  have hd₂ := p.hd₂; have hd₃ := p.hd₃; have hd₄ := p.hd₄; have hr₄ := p.hr₄
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rw [superVec_apply_zero]; exact zero_lt_one
  · rw [superVec_apply_one]; positivity
  · rw [superVec_apply_two, superVec_apply_one]; positivity
  · rw [superVec_apply_three, superVec_apply_two, superVec_apply_one]; positivity

theorem tickRhs_smul_superVec_le (hR₀ : p.R0 ≤ 1) {c : ℝ} (hc : 0 ≤ c) :
    p.tickRhs (fun _ ↦ c • p.superVec) ≤ 0 := by
  have ha₂ : p.d₂ + p.r₂ ≠ 0 := by linarith [p.hd₂, p.hr₂]
  have ha₃ : p.d₃ + p.r₃ ≠ 0 := by linarith [p.hd₃, p.hr₃]
  have ha₄ : p.d₄ + p.r₄ ≠ 0 := by linarith [p.hd₄, p.hr₄]
  have ha₁ : p.d₁ + p.r₁ ≠ 0 := by linarith [p.hd₁, p.hr₁]
  have hexp : Real.exp (-p.d₄ * p.τ₁) * Real.exp (-p.d₃ * p.τ₂) =
      Real.exp (-(p.d₄ * p.τ₁ + p.d₃ * p.τ₂)) := by
    rw [← Real.exp_add]; congr 1; ring
  intro i
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · change p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * (c * p.superVec 3) -
        (p.d₁ + p.r₁) * (c * p.superVec 0) ≤ 0
    have heq : p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * (c * p.superVec 3) -
        (p.d₁ + p.r₁) * (c * p.superVec 0) =
        c * (p.d₁ + p.r₁) * (p.R0 - 1) := by
      simp only [superVec_apply_three, superVec_apply_two, superVec_apply_one, superVec_apply_zero,
        R0_def]
      rw [← hexp]
      field_simp [ha₁, ha₂, ha₃, ha₄]
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc (by linarith [p.hd₁, p.hr₁]))
      (sub_nonpos.mpr hR₀)
  · change p.r₁ * p.g (c * p.superVec 0) - (p.d₂ + p.r₂) * (c * p.superVec 1) ≤ 0
    have h0 : 0 ≤ c * p.superVec 0 := mul_nonneg hc (p.superVec_pos 0).le
    have hgle := p.g_le_linear h0
    have heq : p.r₁ * (p.gDerivZero * (c * p.superVec 0)) -
        (p.d₂ + p.r₂) * (c * p.superVec 1) = 0 := by
      simp only [superVec_apply_zero, superVec_apply_one]
      field_simp [ha₂]; ring
    nlinarith [p.hr₁.le]
  · change p.r₂ * (c * p.superVec 1) - (p.d₃ + p.r₃) * (c * p.superVec 2) ≤ 0
    have heq : p.r₂ * (c * p.superVec 1) - (p.d₃ + p.r₃) * (c * p.superVec 2) = 0 := by
      simp only [superVec_apply_two, superVec_apply_one]
      field_simp [ha₃]; ring
    rw [heq]
  · change (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * (c * p.superVec 2) -
        (p.d₄ + p.r₄) * (c * p.superVec 3) ≤ 0
    have heq : (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * (c * p.superVec 2) -
        (p.d₄ + p.r₄) * (c * p.superVec 3) = 0 := by
      simp only [superVec_apply_three, superVec_apply_two, superVec_apply_one]
      field_simp [ha₄]; ring
    rw [heq]

/-- Explicit positive left-eigenvector weights `w` for the delayed Lyapunov functional. -/
def lyapWeights : Fin 4 → ℝ :=
  let w₁ : ℝ := 1
  let w₄ : ℝ := p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) / (p.d₄ + p.r₄)
  let w₃ : ℝ := (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) / (p.d₃ + p.r₃) * w₄
  let w₂ : ℝ := p.r₂ / (p.d₂ + p.r₂) * w₃
  ![w₁, w₂, w₃, w₄]

@[simp, grind =]
theorem lyapWeights_apply_zero : p.lyapWeights 0 = 1 := rfl

@[simp, grind =]
theorem lyapWeights_apply_three :
    p.lyapWeights 3 = p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) / (p.d₄ + p.r₄) := rfl

@[simp, grind =]
theorem lyapWeights_apply_two :
    p.lyapWeights 2 = (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) / (p.d₃ + p.r₃) * p.lyapWeights 3 :=
  rfl

@[simp, grind =]
theorem lyapWeights_apply_one :
    p.lyapWeights 1 = p.r₂ / (p.d₂ + p.r₂) * p.lyapWeights 2 := rfl

theorem lyapWeights_pos : ∀ i : Fin 4, 0 < p.lyapWeights i := fun i ↦ by
  have hb := p.hb; have hr₂ := p.hr₂; have hr₃ := p.hr₃; have hr₄ := p.hr₄
  have hd₂ := p.hd₂; have hd₃ := p.hd₃; have hd₄ := p.hd₄
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rw [lyapWeights_apply_zero]; exact zero_lt_one
  · rw [lyapWeights_apply_one, lyapWeights_apply_two, lyapWeights_apply_three]; positivity
  · rw [lyapWeights_apply_two, lyapWeights_apply_three]; positivity
  · rw [lyapWeights_apply_three]; positivity

/-- Delayed Lyapunov functional `W(u_t)` (`0 ≤ W` on `C_+`, `W'(t) ≤ -(d₁+r₁) L(t)^2 / (h+M_L)`). -/
def tickLyap (u : ℝ → Fin 4 → ℝ) (t : ℝ) : ℝ :=
  p.lyapWeights 0 * u t 0 + p.lyapWeights 1 * u t 1 + p.lyapWeights 2 * u t 2 +
    p.lyapWeights 3 * u t 3 +
    p.lyapWeights 0 * (p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁)) * (∫ s in (t - p.τ₁)..t, u s 3) +
    p.lyapWeights 3 * ((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂)) * (∫ s in (t - p.τ₂)..t, u s 2)

private lemma hasDerivWithinAt_delayIntegral {f : ℝ → ℝ} (hf : Continuous f) {τ₀ t : ℝ}
    (_ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ ∫ s in (r - τ₀)..r, f s) (f t - f (t - τ₀)) (Ici 0) t := by
  let P : ℝ → ℝ := fun r ↦ ∫ s in (-τ₀)..r, f s
  have hP : ∀ r : ℝ, HasDerivAt P (f r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have heq : (fun r ↦ ∫ s in (r - τ₀)..r, f s) = fun r ↦ P r - P (r - τ₀) := funext fun r ↦ by
    dsimp only [P]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) (-τ₀) (r - τ₀))
      (hf.intervalIntegrable (μ := volume) (r - τ₀) r)
    rw [eq_sub_iff_add_eq', hsplit]
  rw [heq]
  have hd1 := (hP t).hasDerivWithinAt (s := Ici 0)
  have hd2 : HasDerivWithinAt (fun r ↦ P (r - τ₀)) (f (t - τ₀)) (Ici 0) t := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hP (t - τ₀)).comp_hasDerivWithinAt t ((hasDerivWithinAt_id t (Ici 0)).sub_const τ₀)
  exact hd1.sub hd2

/-- **Theorem 4.1(i) (`\label{Exampe}`, global asymptotic stability of `0` in `C_+`)**: if
`p.R0 ≤ 1`, then `0` is Lyapunov stable in `C_+` and globally attractive for all `ϕ ∈ C_+` (both
pointwise in `ℝ⁴` and in the history Banach space `C([-τ, 0], ℝ⁴)`). -/
theorem theorem4_1_i (hR₀ : p.R0 ≤ 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ), 0 ≤ ϕ → ‖ϕ‖ < δ →
      ∀ (t : ℝ) (ht : 0 ≤ t),
        ‖historyMap (p.tickSol ϕ)
          (Continuous.continuousOn (s := Ici (-p.τ)) (p.continuous_tickSol ϕ)) t ht‖ < ε) ∧
    (∀ ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ), 0 ≤ ϕ →
      Tendsto (fun t : ℝ ↦ p.tickSol ϕ t) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦
          if htnn : 0 ≤ t then
            historyMap (p.tickSol ϕ)
              (Continuous.continuousOn (s := Ici (-p.τ)) (p.continuous_tickSol ϕ)) t htnn
          else 0) atTop (𝓝 0)) := by
  let vmin : ℝ := min (p.superVec 0) (min (p.superVec 1) (min (p.superVec 2) (p.superVec 3)))
  let vmax : ℝ := max (p.superVec 0) (max (p.superVec 1) (max (p.superVec 2) (p.superVec 3)))
  have hvmin_pos : 0 < vmin := lt_min (p.superVec_pos 0)
    (lt_min (p.superVec_pos 1) (lt_min (p.superVec_pos 2) (p.superVec_pos 3)))
  have hvmin_le : ∀ i : Fin 4, vmin ≤ p.superVec i := fun i ↦ by
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hvmax_le : ∀ i : Fin 4, p.superVec i ≤ vmax := fun i ↦ by
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hvmax_pos : 0 < vmax := (p.superVec_pos 0).trans_le (hvmax_le 0)
  have hbound : ∀ (ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)), 0 ≤ ϕ →
      ∀ t ≥ -p.τ, p.tickSol ϕ t ≤ (‖ϕ‖ / vmin) • p.superVec := fun ϕ hϕ ↦
    p.tickSol_le_const_of_supersol
      (fun i ↦ mul_nonneg (div_nonneg (norm_nonneg ϕ) hvmin_pos.le) (p.superVec_pos i).le)
      (p.tickRhs_smul_superVec_le hR₀ (div_nonneg (norm_nonneg ϕ) hvmin_pos.le)) hϕ
      fun θ i ↦ by
        have hle : ϕ θ i ≤ ‖ϕ‖ := (le_abs_self _).trans
          ((norm_le_pi_norm (ϕ θ) i).trans (ϕ.norm_coe_le_norm θ))
        calc ϕ θ i ≤ ‖ϕ‖ := hle
          _ = (‖ϕ‖ / vmin) * vmin := by field_simp [hvmin_pos.ne']
          _ ≤ (‖ϕ‖ / vmin) * p.superVec i :=
              mul_le_mul_of_nonneg_left (hvmin_le i) (div_nonneg (norm_nonneg ϕ) hvmin_pos.le)
  refine ⟨fun ε hε ↦ ?_, fun ϕ hϕ ↦ ?_⟩
  · refine ⟨(ε / (2 * vmax)) * vmin, by positivity, fun ϕ hϕ hnorm t ht ↦ ?_⟩
    have hnorm_le : ‖ϕ‖ / vmin < ε / (2 * vmax) := (div_lt_iff₀ hvmin_pos).mpr hnorm
    refine (ContinuousMap.norm_lt_iff _ hε).mpr fun θ ↦ ?_
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_)
      (show ε / 2 < ε by linarith)
    have ht_ge : -p.τ ≤ t + θ.1 := by linarith [ht, θ.2.1]
    have hnn : 0 ≤ p.tickSol ϕ (t + θ.1) i := p.tickSol_nonneg hϕ _ ht_ge i
    have hup : p.tickSol ϕ (t + θ.1) i ≤ (‖ϕ‖ / vmin) * p.superVec i := hbound ϕ hϕ _ ht_ge i
    rw [historyMap_apply, Real.norm_eq_abs, abs_of_nonneg hnn]
    calc p.tickSol ϕ (t + θ.1) i ≤ (‖ϕ‖ / vmin) * p.superVec i := hup
      _ ≤ (ε / (2 * vmax)) * vmax := mul_le_mul hnorm_le.le (hvmax_le i)
          (p.superVec_pos i).le (by positivity)
      _ = ε / 2 := by field_simp [hvmax_pos.ne']
  · let u := p.tickSol ϕ
    have hu_cont : Continuous u := p.continuous_tickSol ϕ
    have hu_sol := p.isTickSol_tickSol hϕ
    have hu_nn := p.tickSol_nonneg hϕ
    have hu_bound : ∀ t ≥ -p.τ, ∀ i : Fin 4, u t i ≤ (‖ϕ‖ / vmin) * p.superVec i :=
      hbound ϕ hϕ
    set ML : ℝ := (‖ϕ‖ / vmin) * vmax
    have hML_nn : 0 ≤ ML := mul_nonneg (div_nonneg (norm_nonneg ϕ) hvmin_pos.le) hvmax_pos.le
    have hu0_le_ML : ∀ t ≥ -p.τ, u t 0 ≤ ML := fun t ht ↦
      (hu_bound t ht 0).trans (mul_le_mul_of_nonneg_left (hvmax_le 0)
        (div_nonneg (norm_nonneg ϕ) hvmin_pos.le))
    have hcomp : ∀ i : Fin 4, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ u s i)
        (p.tickRhs (ODE.historySegment u t) i) (Ici 0) t := fun i t ht ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivWithinAt t (hu_sol.hasDerivWithinAt t ht)
    have hW_nn : ∀ t ≥ 0, 0 ≤ p.tickLyap u t := fun t ht ↦ by
      dsimp only [tickLyap]
      have h3 : 0 ≤ ∫ s in (t - p.τ₁)..t, u s 3 :=
        intervalIntegral.integral_nonneg (by linarith [p.hτ₁]) fun s hs ↦
          hu_nn s (by linarith [hs.1, ht, show p.τ₁ ≤ p.τ from le_max_left _ _]) 3
      have h2 : 0 ≤ ∫ s in (t - p.τ₂)..t, u s 2 :=
        intervalIntegral.integral_nonneg (by linarith [p.hτ₂]) fun s hs ↦
          hu_nn s (by linarith [hs.1, ht, show p.τ₂ ≤ p.τ from le_max_right _ _]) 2
      have h0 : 0 ≤ u t 0 := hu_nn t (by linarith [p.τ_nonneg]) 0
      have h1 : 0 ≤ u t 1 := hu_nn t (by linarith [p.τ_nonneg]) 1
      have h2' : 0 ≤ u t 2 := hu_nn t (by linarith [p.τ_nonneg]) 2
      have h3' : 0 ≤ u t 3 := hu_nn t (by linarith [p.τ_nonneg]) 3
      have hw0 := (p.lyapWeights_pos 0).le
      have hw1 := (p.lyapWeights_pos 1).le
      have hw2 := (p.lyapWeights_pos 2).le
      have hw3 := (p.lyapWeights_pos 3).le
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg hw0 h0) (mul_nonneg hw1 h1)) (mul_nonneg hw2 h2')) (mul_nonneg hw3 h3'))
        (mul_nonneg (mul_nonneg hw0 (mul_nonneg (mul_nonneg p.hb.le p.hr₄.le) (Real.exp_nonneg _)))
          h3))
        (mul_nonneg (mul_nonneg hw3 (mul_nonneg (div_nonneg p.hr₃.le (by norm_num))
          (Real.exp_nonneg _))) h2)
    have ha₂ : p.d₂ + p.r₂ ≠ 0 := by linarith [p.hd₂, p.hr₂]
    have ha₃ : p.d₃ + p.r₃ ≠ 0 := by linarith [p.hd₃, p.hr₃]
    have ha₄ : p.d₄ + p.r₄ ≠ 0 := by linarith [p.hd₄, p.hr₄]
    have ha₁ : p.d₁ + p.r₁ ≠ 0 := by linarith [p.hd₁, p.hr₁]
    have hexp : Real.exp (-p.d₄ * p.τ₁) * Real.exp (-p.d₃ * p.τ₂) =
        Real.exp (-(p.d₄ * p.τ₁ + p.d₃ * p.τ₂)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hu0_cont : Continuous (fun s ↦ u s 0) := (continuous_apply 0).comp hu_cont
    have hu1_cont : Continuous (fun s ↦ u s 1) := (continuous_apply 1).comp hu_cont
    have hu2_cont : Continuous (fun s ↦ u s 2) := (continuous_apply 2).comp hu_cont
    have hu3_cont : Continuous (fun s ↦ u s 3) := (continuous_apply 3).comp hu_cont
    have hW_deriv : ∀ t ≥ 0, HasDerivWithinAt (p.tickLyap u)
        ((p.d₁ + p.r₁) * u t 0 * (p.R0 * p.h / (p.h + u t 0) - 1)) (Ici 0) t := fun t ht ↦ by
      have hd0 := (hcomp 0 t ht).const_mul (p.lyapWeights 0)
      have hd1 := (hcomp 1 t ht).const_mul (p.lyapWeights 1)
      have hd2 := (hcomp 2 t ht).const_mul (p.lyapWeights 2)
      have hd3 := (hcomp 3 t ht).const_mul (p.lyapWeights 3)
      have hdi1 := (hasDerivWithinAt_delayIntegral hu3_cont (τ₀ := p.τ₁) ht).const_mul
        (p.lyapWeights 0 * (p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁)))
      have hdi2 := (hasDerivWithinAt_delayIntegral hu2_cont (τ₀ := p.τ₂) ht).const_mul
        (p.lyapWeights 3 * ((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂)))
      have hsum : HasDerivWithinAt (p.tickLyap u) _ (Ici 0) t :=
        (((((hd0.add hd1).add hd2).add hd3).add hdi1).add hdi2).congr
          (fun _ _ ↦ by simp only [tickLyap, Pi.add_apply]) (by simp only [tickLyap, Pi.add_apply])
      refine hsum.congr_deriv ?_
      simp only [tickRhs_apply_zero, tickRhs_apply_one, tickRhs_apply_two, tickRhs_apply_three,
        ODE.historySegment_apply, add_zero, sub_eq_add_neg, lyapWeights_apply_zero,
        lyapWeights_apply_one, lyapWeights_apply_two, lyapWeights_apply_three, g_def, R0_def,
        gDerivZero_def]
      rw [← hexp]
      have hh0 : p.h ≠ 0 := p.hh.ne'
      have hu0_nn : 0 ≤ u t 0 := hu_nn t (by linarith [p.τ_nonneg]) 0
      have hhu : p.h + u t 0 ≠ 0 := by linarith [p.hh]
      field_simp [ha₁, ha₂, ha₃, ha₄, hh0, hhu]
      ring
    have hW_ineq : ∀ t ≥ 0, (p.d₁ + p.r₁) / (p.h + ML) * u t 0 ^ 2 ≤
        -((p.d₁ + p.r₁) * u t 0 * (p.R0 * p.h / (p.h + u t 0) - 1)) := fun t _ht ↦ by
      have hu0_nn : 0 ≤ u t 0 := hu_nn t (by linarith [p.τ_nonneg]) 0
      have hu0_le : u t 0 ≤ ML := hu0_le_ML t (by linarith [p.τ_nonneg])
      have hh_pos : 0 < p.h + u t 0 := by linarith [p.hh]
      have hhM_pos : 0 < p.h + ML := by linarith [p.hh]
      have hfrac1 : 1 - p.R0 * p.h / (p.h + u t 0) ≥ u t 0 / (p.h + u t 0) := by
        rw [ge_iff_le, le_sub_iff_add_le, ← add_div, div_le_one hh_pos]
        nlinarith [p.hh.le]
      have hfrac2 : u t 0 / (p.h + ML) ≤ u t 0 / (p.h + u t 0) :=
        div_le_div_of_nonneg_left hu0_nn hh_pos (by linarith)
      calc (p.d₁ + p.r₁) / (p.h + ML) * u t 0 ^ 2
          = (p.d₁ + p.r₁) * u t 0 * (u t 0 / (p.h + ML)) := by ring
        _ ≤ (p.d₁ + p.r₁) * u t 0 * (1 - p.R0 * p.h / (p.h + u t 0)) :=
            mul_le_mul_of_nonneg_left (hfrac2.trans hfrac1)
              (mul_nonneg (by linarith [p.hd₁, p.hr₁]) hu0_nn)
        _ = -((p.d₁ + p.r₁) * u t 0 * (p.R0 * p.h / (p.h + u t 0) - 1)) := by ring
    have hint_u0 : ∀ T ≥ 0, ∫ t in 0..T, u t 0 ^ 2 ≤
        ((p.h + ML) / (p.d₁ + p.r₁)) * p.tickLyap u 0 := fun T hT ↦ by
      have hW_cont : ContinuousOn (p.tickLyap u) (Icc 0 T) :=
        ContinuousOn.mono (fun t (ht : 0 ≤ t) ↦ (hW_deriv t ht).continuousWithinAt)
          Icc_subset_Ici_self
      have hderiv_cont : ContinuousOn (fun t ↦
          (p.d₁ + p.r₁) * u t 0 * (p.R0 * p.h / (p.h + u t 0) - 1)) (Icc 0 T) := by
        have hpos_den : ∀ t ∈ Icc 0 T, p.h + u t 0 ≠ 0 := fun t ht ↦ by
          have ht0 : 0 ≤ u t 0 := hu_nn t (by linarith [ht.1, p.τ_nonneg]) 0
          linarith [p.hh]
        have h0 : ContinuousOn (fun t ↦ u t 0) (Icc 0 T) := hu0_cont.continuousOn
        exact (continuousOn_const.mul h0).mul
          ((continuousOn_const.div (continuousOn_const.add h0) hpos_den).sub continuousOn_const)
      have hftc : ∫ t in 0..T, (p.d₁ + p.r₁) * u t 0 * (p.R0 * p.h / (p.h + u t 0) - 1) =
          p.tickLyap u T - p.tickLyap u 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hW_cont
          (fun t ht ↦ (hW_deriv t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1))
          (hderiv_cont.intervalIntegrable_of_Icc hT)
      have hint_neg : ∫ t in 0..T,
          -((p.d₁ + p.r₁) * u t 0 * (p.R0 * p.h / (p.h + u t 0) - 1)) ≤ p.tickLyap u 0 := by
        rw [intervalIntegral.integral_neg, hftc]
        linarith [hW_nn T hT]
      have hu0_int : IntervalIntegrable (fun t ↦ (p.d₁ + p.r₁) / (p.h + ML) * u t 0 ^ 2)
          volume 0 T :=
        (continuousOn_const.mul (hu0_cont.continuousOn.pow 2)).intervalIntegrable_of_Icc hT
      have hmono : ∫ t in 0..T, (p.d₁ + p.r₁) / (p.h + ML) * u t 0 ^ 2 ≤
          ∫ t in 0..T, -((p.d₁ + p.r₁) * u t 0 * (p.R0 * p.h / (p.h + u t 0) - 1)) :=
        intervalIntegral.integral_mono_on hT hu0_int (hderiv_cont.neg.intervalIntegrable_of_Icc hT)
          fun t ht ↦ hW_ineq t ht.1
      rw [intervalIntegral.integral_const_mul] at hmono
      have hpos_coeff : 0 < (p.d₁ + p.r₁) / (p.h + ML) :=
        div_pos (by linarith [p.hd₁, p.hr₁]) (by linarith [p.hh, hML_nn])
      have hbound_int : (p.d₁ + p.r₁) / (p.h + ML) * ∫ t in 0..T, u t 0 ^ 2 ≤ p.tickLyap u 0 :=
        hmono.trans hint_neg
      rw [show (p.h + ML) / (p.d₁ + p.r₁) * p.tickLyap u 0 =
          p.tickLyap u 0 / ((p.d₁ + p.r₁) / (p.h + ML)) by
        field_simp [ha₁, (by linarith [p.hh, hML_nn] : p.h + ML ≠ 0)]]
      exact (le_div_iff₀' hpos_coeff).mpr hbound_int
    let K₀ : ℝ := p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * ML + (p.d₁ + p.r₁) * ML
    have hK₀_nn : 0 ≤ K₀ := by
      have := p.hb; have := p.hr₄; have := p.hd₁; have := p.hr₁; positivity
    have hbound_deriv : ∀ t ∈ Ici (0 : ℝ), ‖p.tickRhs (ODE.historySegment u t) 0‖ ≤ K₀ :=
      fun t (ht : 0 ≤ t) ↦ by
        simp only [tickRhs_apply_zero, ODE.historySegment_apply]
        rw [add_zero, show t + -p.τ₁ = t - p.τ₁ by ring, Real.norm_eq_abs]
        have h3_le : |u (t - p.τ₁) 3| ≤ ML := by
          have ht3 : -p.τ ≤ t - p.τ₁ := by linarith [ht, show p.τ₁ ≤ p.τ from le_max_left _ _]
          have h3_nn : 0 ≤ u (t - p.τ₁) 3 := hu_nn _ ht3 3
          rw [abs_of_nonneg h3_nn]
          exact (hu_bound _ ht3 3).trans (mul_le_mul_of_nonneg_left (hvmax_le 3)
            (div_nonneg (norm_nonneg ϕ) hvmin_pos.le))
        have h0_le : |u t 0| ≤ ML := by
          have h0_nn : 0 ≤ u t 0 := hu_nn t (by linarith [p.τ_nonneg]) 0
          rw [abs_of_nonneg h0_nn]
          exact hu0_le_ML t (by linarith [p.τ_nonneg])
        have h1 : |p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * u (t - p.τ₁) 3| ≤
            p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * ML := by
          rw [abs_mul, abs_of_pos (mul_pos (mul_pos p.hb p.hr₄) (Real.exp_pos _))]
          exact mul_le_mul_of_nonneg_left h3_le
            (mul_nonneg (mul_nonneg p.hb.le p.hr₄.le) (Real.exp_nonneg _))
        have h2 : |(p.d₁ + p.r₁) * u t 0| ≤ (p.d₁ + p.r₁) * ML := by
          rw [abs_mul, abs_of_pos (by linarith [p.hd₁, p.hr₁])]
          exact mul_le_mul_of_nonneg_left h0_le (by linarith [p.hd₁, p.hr₁])
        exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hu0_lip : ∀ s t : ℝ, 0 ≤ t → t ≤ s → |u s 0 - u t 0| ≤ K₀ * (s - t) :=
      fun s t ht hts ↦ by
        have hmv := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r (hr : 0 ≤ r) ↦ hcomp 0 r hr) hbound_deriv (mem_Ici.mpr ht)
          (mem_Ici.mpr (ht.trans hts))
        rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hts)] at hmv
    have hC_nn : 0 ≤ ((p.h + ML) / (p.d₁ + p.r₁)) * p.tickLyap u 0 :=
      mul_nonneg (div_nonneg (by linarith [p.hh, hML_nn]) (by linarith [p.hd₁, p.hr₁]))
        (hW_nn 0 le_rfl)
    have hu0_lim : Tendsto (fun t ↦ u t 0) atTop (𝓝 0) :=
      barbalat_sq_of_lipschitz hC_nn hK₀_nn
        (fun t ht ↦ hu_nn t (by linarith [p.τ_nonneg]) 0)
        hu0_cont.continuousOn hu0_lip hint_u0
    have hu1_lim : Tendsto (fun t ↦ u t 1) atTop (𝓝 0) := by
      have hg_cont : ContinuousOn (fun t ↦ p.r₁ * p.g (u t 0)) (Ici 0) :=
        continuousOn_const.mul ((continuousOn_const.mul hu0_cont.continuousOn).div
            (continuousOn_const.add hu0_cont.continuousOn) fun t (ht : 0 ≤ t) ↦ by
              have hu0_nn : 0 ≤ u t 0 := hu_nn t (by linarith [p.τ_nonneg]) 0
              linarith [p.hh])
      have hg_lim : Tendsto (fun t ↦ p.r₁ * p.g (u t 0)) atTop (𝓝 0) := by
        have hg0 : ContinuousAt p.g 0 := by
          change ContinuousAt (fun L ↦ p.N_cap * L / (p.h + L)) 0
          exact (continuousAt_const.mul continuousAt_id).div
            (continuousAt_const.add continuousAt_id) (by simp [p.hh.ne'])
        simpa [p.g_zero] using (hg0.tendsto.comp hu0_lim).const_mul p.r₁
      have hres : Tendsto (fun t ↦ u t 1) atTop (𝓝 (0 / (p.d₂ + p.r₂))) :=
        tendsto_of_integrating_factor (by linarith [p.hd₂, p.hr₂])
          hu1_cont.continuousOn hg_cont
          (fun t ht ↦ by
            have h := hcomp 1 t ht
            simpa only [tickRhs_apply_one, ODE.historySegment_apply, add_zero] using h)
          hg_lim
      simpa only [zero_div] using hres
    have hu2_lim : Tendsto (fun t ↦ u t 2) atTop (𝓝 0) := by
      have hf2_cont : ContinuousOn (fun t ↦ p.r₂ * u t 1) (Ici 0) :=
        (continuous_const.mul hu1_cont).continuousOn
      have hf2_lim : Tendsto (fun t ↦ p.r₂ * u t 1) atTop (𝓝 0) := by
        simpa only [mul_zero] using hu1_lim.const_mul p.r₂
      have hres : Tendsto (fun t ↦ u t 2) atTop (𝓝 (0 / (p.d₃ + p.r₃))) :=
        tendsto_of_integrating_factor (by linarith [p.hd₃, p.hr₃])
          hu2_cont.continuousOn hf2_cont
          (fun t ht ↦ by
            have h := hcomp 2 t ht
            simpa only [tickRhs_apply_two, ODE.historySegment_apply, add_zero] using h)
          hf2_lim
      simpa only [zero_div] using hres
    have hu3_lim : Tendsto (fun t ↦ u t 3) atTop (𝓝 0) := by
      let f3 : ℝ → ℝ := fun t ↦ (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * u (t - p.τ₂) 2
      have hf3_cont : ContinuousOn f3 (Ici 0) :=
        continuousOn_const.mul (hu2_cont.comp (continuous_id.sub continuous_const)).continuousOn
      have hf3_lim : Tendsto f3 atTop (𝓝 0) := by
        have hshift : Tendsto (fun t : ℝ ↦ t - p.τ₂) atTop atTop :=
          tendsto_atTop_add_const_right atTop (-p.τ₂) tendsto_id
        have h := (hu2_lim.comp hshift).const_mul ((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂))
        simpa only [f3, mul_zero, Function.comp_apply] using h
      have hres : Tendsto (fun t ↦ u t 3) atTop (𝓝 (0 / (p.d₄ + p.r₄))) :=
        tendsto_of_integrating_factor (by linarith [p.hd₄, p.hr₄])
          hu3_cont.continuousOn hf3_cont
          (fun t ht ↦ by
            have h := hcomp 3 t ht
            simpa only [f3, tickRhs_apply_three, ODE.historySegment_apply, add_zero,
              sub_eq_add_neg] using h)
          hf3_lim
      simpa only [zero_div] using hres
    have hpt_lim : Tendsto (fun t : ℝ ↦ p.tickSol ϕ t) atTop (𝓝 0) :=
      tendsto_pi_nhds.mpr fun i ↦ by
        fin_cases i
        · exact hu0_lim
        · exact hu1_lim
        · exact hu2_lim
        · exact hu3_lim
    refine ⟨hpt_lim, ?_⟩
    rw [Metric.tendsto_atTop] at hpt_lim ⊢
    intro ε hε
    obtain ⟨T₁, hT₁⟩ := hpt_lim (ε / 2) (by positivity)
    refine ⟨max T₁ 0 + p.τ, fun t ht ↦ ?_⟩
    have htnn : 0 ≤ t := by linarith [le_max_right T₁ 0, p.τ_nonneg, ht]
    rw [dite_eq_left htnn, dist_zero_right]
    refine (ContinuousMap.norm_lt_iff _ hε).mpr fun s ↦ ?_
    have hts : T₁ ≤ t + s.1 := by linarith [le_max_left T₁ 0, ht, s.2.1]
    have hd := hT₁ (t + s.1) hts
    rw [dist_zero_right] at hd
    simpa only [historyMap_apply] using hd.trans (by linarith)

end Theorem41i

/-! ### Subthreshold parameter witness (`0 < R0 < 1`) -/

section SubthresholdWitness

private def subthresholdTickSystem : BlackLeggedTickSystem where
  b := 1
  r₁ := 1
  r₂ := 1
  r₃ := 1
  r₄ := 1
  d₁ := 1
  d₂ := 1
  d₃ := 1
  d₄ := 1
  τ₁ := 1
  τ₂ := 1
  N_cap := 1
  h := 1
  hb := zero_lt_one
  hr₁ := zero_lt_one
  hr₂ := zero_lt_one
  hr₃ := zero_lt_one
  hr₄ := zero_lt_one
  hd₁ := zero_lt_one
  hd₂ := zero_lt_one
  hd₃ := zero_lt_one
  hd₄ := zero_lt_one
  hτ₁ := zero_lt_one
  hτ₂ := zero_lt_one
  hN_cap := zero_lt_one
  hh := zero_lt_one

/-- Joint non-vacuity and subthreshold witness for **Theorem 4.1(i)**: there exists a valid
`BlackLeggedTickSystem` with `0 < p.R0 < 1` (`p.R0 ≤ 1`), for which every nonnegative initial
history `ϕ ∈ C_+` satisfies `p.tickSol ϕ t → 0` as `t → ∞`. -/
theorem exists_tickSystem_R0_le_one :
    ∃ p : BlackLeggedTickSystem, 0 < p.R0 ∧ p.R0 < 1 ∧ p.R0 ≤ 1 ∧
      (∀ ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ), 0 ≤ ϕ →
        Tendsto (fun t : ℝ ↦ p.tickSol ϕ t) atTop (𝓝 0)) := by
  have hR0_pos : 0 < subthresholdTickSystem.R0 := subthresholdTickSystem.R0_pos
  have hR0_lt : subthresholdTickSystem.R0 < 1 := by
    rw [R0_def, gDerivZero_def]
    simp only [subthresholdTickSystem]
    have hexp : Real.exp (-((1 : ℝ) * 1 + 1 * 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    have hmul : (1 / 2 : ℝ) * 1 * (1 / 1) * Real.exp (-((1 : ℝ) * 1 + 1 * 1)) *
        ((1 / (1 + 1)) * (1 / (1 + 1)) * (1 / (1 + 1)) * (1 / (1 + 1))) ≤
        (1 / 2 : ℝ) * 1 * (1 / 1) * 1 *
        ((1 / (1 + 1)) * (1 / (1 + 1)) * (1 / (1 + 1)) * (1 / (1 + 1))) := by
      gcongr
    linarith [show (1 / 2 : ℝ) * 1 * (1 / 1) * 1 *
      ((1 / (1 + 1)) * (1 / (1 + 1)) * (1 / (1 + 1)) * (1 / (1 + 1))) < 1 by norm_num]
  have hR0_le : subthresholdTickSystem.R0 ≤ 1 := hR0_lt.le
  exact ⟨subthresholdTickSystem, hR0_pos, hR0_lt, hR0_le, fun ϕ hϕ ↦
    ((subthresholdTickSystem.theorem4_1_i hR0_le).2 ϕ hϕ).1⟩

end SubthresholdWitness

end BlackLeggedTickSystem

end Papers.arxiv_2302_12613
