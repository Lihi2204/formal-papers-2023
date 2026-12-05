module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Giovanni Mascali,
   "Forest fire spreading: a nonlinear stochastic model continuous in space and time",
   arXiv:2309.00660 (v1), https://arxiv.org/abs/2309.00660. Original paper copyright (c) 2023
   Roberto Beneduci, Giovanni Mascali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_00660.BanachFieldSpace
public import Papers.arxiv_2309_00660.BurningProcess
public import Papers.arxiv_2309_00660.MemorylessModel
public import Papers.arxiv_2309_00660.MemoryModel
public import Papers.arxiv_2309_00660.MemoryOperators
public import Papers.arxiv_2309_00660.MemoryInvariance
public import Papers.arxiv_2309_00660.GlobalMemorySolution
public import Papers.arxiv_2309_00660.GlobalMemorylessExistence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Asymptotic Decay of Firing-Tree Density in the Memory and Memoryless Models

Formalization in Lean 4 (under standard Lean axioms) of Appendix Subsection "Asymptotic behaviour"
of Roberto Beneduci and Giovanni Mascali, *Forest fire spreading: a nonlinear stochastic model
continuous in space and time* (`arXiv:2309.00660v1`).

## Main declarations

* `Papers.arxiv_2309_00660.hasDerivAt_memory_exp_firing_eq_neg_mul_sub_deriv_green`,
  `Papers.arxiv_2309_00660.hasDerivAt_memory_exp_sum_eq_neg_mul`,
  `Papers.arxiv_2309_00660.memory_exp_sum_eq_initial_sub_integral`:
  time derivatives and integral balance for admissible solutions with $\pi(s) = \exp(-\beta s)$.
* `Papers.arxiv_2309_00660.exists_tendsto_memory_green_atTop`,
  `Papers.arxiv_2309_00660.exists_tendsto_memory_exp_sum_atTop`,
  `Papers.arxiv_2309_00660.tendsto_memory_exp_firing_atTop_nhds_zero`,
  `Papers.arxiv_2309_00660.tendsto_memory_exp_sum_deriv_atTop_nhds_zero`,
  `Papers.arxiv_2309_00660.tendsto_memoryGlobalSolF_exp_atTop_nhds_zero`:
  monotone limits of $\psi^G$ and $\psi^F + \psi^G$, decay $\psi^F(t, \mathbf{x}) \to 0$ and
  derivative decay for $\beta > 0$ with zero time-continuity assumptions on $W$, and
  specialization to `memoryGlobalSolF` (Theorem 4.4).
* `Papers.arxiv_2309_00660.tendsto_memoryless_firing_atTop_nhds_zero_of_integral_atTop`,
  `Papers.arxiv_2309_00660.tendsto_memoryless_firing_atTop_nhds_zero`,
  `Papers.arxiv_2309_00660.tendsto_memoryless_firing_atTop_nhds_zero_of_const_rate`,
  `Papers.arxiv_2309_00660.tendsto_memorylessGlobalSolF_atTop_nhds_zero`,
  `Papers.arxiv_2309_00660.tendsto_memorylessGlobalSolF_atTop_nhds_zero_of_lower_bound`:
  memoryless decay $\psi^F(t, \mathbf{x}) \to 0$ under $\int_0^t \alpha(\tau, \mathbf{x})\,d\tau
  \to +\infty$ (and $\alpha \ge \beta > 0$) with zero time-continuity assumptions on $W$ or
  $\alpha$, and specializations to `memorylessGlobalSolF` (Theorem 4.5).

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex` (`arXiv:2309.00660v1`), Appendix Subsection "Asymptotic
  behaviour" (lines 1326–1354: Theorems 4.4 and 4.5).

## Formalization Notes

- In Theorem 4.4 (lines 1345–1346), monotone convergence of $\psi^F + \psi^G$ alone does not force
  derivative convergence to $0$ (`exists_antitone_nonneg_tendsto_not_deriv_tendsto_zero` in
  `Papers/arxiv_2309_00660/Errata.lean`); we combine antitonicity of $\psi^G$ with the integral
  dissipation balance and deduce derivative decay from $\psi^F(t, \mathbf{x}) \to 0$.
- In Theorem 4.5 (lines 1352–1354), asymptotic extinction for time-varying $\alpha(t, \mathbf{x})$
  requires $\int_0^t \alpha(\tau, \mathbf{x})\,d\tau \to +\infty$; see
  `README.md#formalization-notes`.
-/

public section

open MeasureTheory Filter Set Function
open scoped Topology Interval

namespace Papers.arxiv_2309_00660

/-! ### 1. Internal Monotone Limit and Integral Dissipation Principles -/

section DecayPrinciple

private lemma uIcc_subset_Ici_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    uIcc a b ⊆ Ici 0 := fun _ hx ↦ (le_min ha hb).trans hx.1

private lemma ContinuousOn.intervalIntegrable_of_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Ici 0)) (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable f volume a b :=
  (hf.mono (uIcc_subset_Ici_of_nonneg ha hb)).intervalIntegrable

private lemma exists_tendsto_atTop_of_antitoneOn_nonneg {h : ℝ → ℝ}
    (hant : AntitoneOn h (Ici 0)) (hnn : ∀ t ≥ 0, 0 ≤ h t) :
    ∃ L ≥ 0, Tendsto h atTop (𝓝 L) := by
  let h0 : ℝ → ℝ := fun t ↦ h (max 0 t)
  have hh0_ant : Antitone h0 := fun t1 t2 hle ↦
    hant (le_max_left 0 t1) (le_max_left 0 t2) (max_le_max_left 0 hle)
  have hh0_bdd : BddBelow (range h0) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact hnn (max 0 t) (le_max_left 0 t)⟩
  refine ⟨⨅ t, h0 t, le_ciInf fun t ↦ hnn (max 0 t) (le_max_left 0 t),
    (tendsto_atTop_ciInf hh0_ant hh0_bdd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp [h0]; rw [max_eq_right ht]

private lemma tendsto_zero_of_nonneg_of_sum_sub_integral_le {f g r : ℝ → ℝ}
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hg_nn : ∀ t ≥ 0, 0 ≤ g t)
    (hf_cont : ContinuousOn f (Ici 0)) (hg_ant : AntitoneOn g (Ici 0))
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr_int : ∀ t ≥ 0, IntervalIntegrable r volume 0 t)
    (hr_div : Tendsto (fun t ↦ ∫ tau in (0 : ℝ)..t, r tau) atTop atTop)
    (hbal : ∀ ⦃t1 t2 : ℝ⦄, 0 ≤ t1 → t1 ≤ t2 →
      f t2 + g t2 ≤ f t1 + g t1 - ∫ tau in t1..t2, r tau * f tau) :
    (∃ L ≥ 0, Tendsto (fun t ↦ f t + g t) atTop (𝓝 L)) ∧
      (∃ L_G ≥ 0, Tendsto g atTop (𝓝 L_G)) ∧ Tendsto f atTop (𝓝 0) := by
  have hsum_ant : AntitoneOn (fun t ↦ f t + g t) (Ici 0) := fun t1 ht1 t2 _ hle ↦ by
    have hint_nn : 0 ≤ ∫ tau in t1..t2, r tau * f tau :=
      intervalIntegral.integral_nonneg hle fun tau htau ↦
        mul_nonneg (hr_nn tau (ht1.trans htau.1)) (hf_nn tau (ht1.trans htau.1))
    linarith [hbal ht1 hle]
  obtain ⟨L, hL_nn, hL_lim⟩ := exists_tendsto_atTop_of_antitoneOn_nonneg hsum_ant
    (fun t ht ↦ add_nonneg (hf_nn t ht) (hg_nn t ht))
  obtain ⟨L_G, hLG_nn, hLG_lim⟩ := exists_tendsto_atTop_of_antitoneOn_nonneg hg_ant hg_nn
  refine ⟨⟨L, hL_nn, hL_lim⟩, ⟨L_G, hLG_nn, hLG_lim⟩, ?_⟩
  let L_F : ℝ := L - L_G
  have hF_lim : Tendsto f atTop (𝓝 L_F) := by simpa [L_F] using hL_lim.sub hLG_lim
  have hLF_nn : 0 ≤ L_F := ge_of_tendsto hF_lim
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hf_nn t ht)
  suffices hLF_zero : L_F = 0 by rwa [hLF_zero] at hF_lim
  by_contra hne
  have hLF_pos : 0 < L_F := lt_of_le_of_ne hLF_nn (Ne.symm hne)
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp
    ((tendsto_order.mp hF_lim).1 (L_F / 2) (half_lt_self hLF_pos))
  let T1 : ℝ := max 0 T0
  have hT1_nn : 0 ≤ T1 := le_max_left 0 T0
  let C_target : ℝ := (∫ tau in (0 : ℝ)..T1, r tau) + 2 * (f T1 + g T1 + 1) / L_F
  obtain ⟨T2, hT2⟩ := (tendsto_atTop.mp hr_div C_target).exists_forall_of_atTop
  let t2 : ℝ := max T1 T2
  have ht2_ge_T1 : T1 ≤ t2 := le_max_left T1 T2
  have ht2_nn : 0 ≤ t2 := hT1_nn.trans ht2_ge_T1
  have hr_T1_t2 : IntervalIntegrable r volume T1 t2 := (hr_int t2 ht2_nn).mono_set
    (by rw [uIcc_of_le ht2_ge_T1, uIcc_of_le ht2_nn]; exact Icc_subset_Icc hT1_nn le_rfl)
  have hrem_ge : 2 * (f T1 + g T1 + 1) / L_F ≤ ∫ tau in T1..t2, r tau := by
    have hr_ge : C_target ≤ ∫ tau in (0 : ℝ)..t2, r tau := hT2 t2 (le_max_right T1 T2)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hr_int T1 hT1_nn) hr_T1_t2
    dsimp [C_target] at hr_ge; linarith
  have hrf_int :=
    hr_T1_t2.mul_continuousOn (hf_cont.mono (uIcc_subset_Ici_of_nonneg hT1_nn ht2_nn))
  have hint_mono : (L_F / 2) * (∫ tau in T1..t2, r tau) ≤ ∫ tau in T1..t2, r tau * f tau := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht2_ge_T1 (hr_T1_t2.const_mul (L_F / 2)) hrf_int
      fun tau htau ↦ ?_
    nlinarith [(hT0 tau ((le_max_right 0 T0).trans htau.1)).le, hr_nn tau (hT1_nn.trans htau.1)]
  have hprod_ge : f T1 + g T1 + 1 ≤ (L_F / 2) * ∫ tau in T1..t2, r tau := by
    have h1 : f T1 + g T1 + 1 = (L_F / 2) * (2 * (f T1 + g T1 + 1) / L_F) := by
      field_simp [hLF_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hrem_ge (half_pos hLF_pos).le]
  linarith [hbal hT1_nn ht2_ge_T1, add_nonneg (hf_nn t2 ht2_nn) (hg_nn t2 ht2_nn)]

end DecayPrinciple

/-! ### 2. Memory Model with Exponential Survival $\pi(s) = \exp(-\beta s)$ -/

section MemoryExponentialAsymptotics

variable {X : Type*} [MeasurableSpace X]

/-- For any admissible pair $(\psi^F, \psi^G) \in S$, the green-tree density
$\psi^G(t, \mathbf{x})$ converges as $t \to \infty$ to a finite nonnegative limit
$L_G(\mathbf{x}) \ge 0$. -/
theorem exists_tendsto_memory_green_atTop {M psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ}
    (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG) (x : X) :
    ∃ L_G ≥ 0, Tendsto (fun t ↦ psiG t x) atTop (𝓝 L_G) :=
  exists_tendsto_atTop_of_antitoneOn_nonneg (hS.antitoneOn_G x)
    (fun t ht ↦ (hS.bounds_G t ht x).1)

private lemma continuousOn_fireSpreadingFlux_of_bddAbove_M {μ : Measure X} [IsFiniteMeasure μ]
    {W : ℝ → X → X → ℝ} {M psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ} {W_bar : ℝ} {x : X}
    (hM_bdd : BddAbove (Set.range M)) (hW_bounds : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y ∧ W t x y ≤ W_bar)
    (hW_cont : ∀ x y, ContinuousOn (fun t ↦ W t x y) (Ici 0))
    (hW_meas : ∀ t ≥ 0, Measurable (fun p : X × X ↦ W t p.1 p.2))
    (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG) :
    ContinuousOn (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) (Ici 0) :=
  continuousOn_fireSpreadingFlux hS
    (fun y ↦ le_csSup (hM_bdd.insert 0) (Set.mem_insert_of_mem 0 ⟨y, rfl⟩))
    (fun t ht y ↦ hW_bounds t ht x y) (fun y ↦ hW_cont x y)
    (fun t ht ↦ (hW_meas t ht).comp measurable_prodMk_left)

private lemma exists_memory_exp_clamped_ext {μ : Measure X} {W : ℝ → X → X → ℝ}
    {psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ} {beta : ℝ} {x : X}
    (ha_cont : ContinuousOn (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) (Ici 0))
    (hSol : IsMemoryIntegralSolution μ W (fun s ↦ Real.exp (-beta * s)) psiF0 psiG0 psiF psiG) :
    ∃ F0 G0 : ℝ → ℝ, (∀ s ≥ 0, F0 s = psiF s x ∧ G0 s = psiG s x) ∧ ∀ s : ℝ,
      HasDerivAt F0 (-beta * F0 s + fireSpreadingFlux μ psiG W psiF (max 0 s) x) s ∧
      HasDerivAt G0 (-fireSpreadingFlux μ psiG W psiF (max 0 s) x) s := by
  let a0 : ℝ → ℝ := fun tau ↦ fireSpreadingFlux μ psiG W psiF (max 0 tau) x
  let F0 : ℝ → ℝ := fun s ↦ Real.exp (-beta * s) *
    (psiF 0 x + ∫ tau in (0 : ℝ)..s, a0 tau * Real.exp (beta * tau))
  let G0 : ℝ → ℝ := fun s ↦ psiG 0 x - ∫ tau in (0 : ℝ)..s, a0 tau
  have ha0_cont : Continuous a0 :=
    ha_cont.comp_continuous (continuous_const.max continuous_id) fun tau ↦ le_max_left 0 tau
  have ha0_exp_cont : Continuous (fun tau ↦ a0 tau * Real.exp (beta * tau)) :=
    ha0_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  refine ⟨F0, G0, fun s hs ↦ ⟨?_, ?_⟩, fun s ↦ ?_⟩
  · dsimp [F0, a0]; rw [hSol.eq_F s hs x, memorySurvivingIgnited_exp_eq_mul_integral]
    have hcongr : (∫ tau in (0 : ℝ)..s,
        fireSpreadingFlux μ psiG W psiF (max 0 tau) x * Real.exp (beta * tau)) =
        ∫ tau in (0 : ℝ)..s, fireSpreadingFlux μ psiG W psiF tau x * Real.exp (beta * tau) :=
      intervalIntegral.integral_congr fun tau htau ↦ by
        rw [uIcc_of_le hs] at htau; rw [max_eq_right htau.1]
    rw [hcongr]; ring
  · dsimp [G0, a0]; rw [hSol.eq_G s hs x, cumulativeIgnitedDensity_def]; congr 1
    exact intervalIntegral.integral_congr fun tau htau ↦ by
      rw [uIcc_of_le hs] at htau; rw [max_eq_right htau.1]
  · have hF0_d := (hasDerivAt_expSurvival beta s).mul
      ((intervalIntegral.integral_hasDerivAt_right (ha0_exp_cont.intervalIntegrable 0 s)
        (ha0_exp_cont.stronglyMeasurableAtFilter volume (𝓝 s))
        ha0_exp_cont.continuousAt).const_add (psiF 0 x))
    have hG0_d := (intervalIntegral.integral_hasDerivAt_right (ha0_cont.intervalIntegrable 0 s)
      (ha0_cont.stronglyMeasurableAtFilter volume (𝓝 s))
      ha0_cont.continuousAt).const_sub (psiG 0 x)
    refine ⟨hF0_d.congr_deriv ?_, hG0_d⟩
    have hexp_cancel : Real.exp (-beta * s) * Real.exp (beta * s) = 1 := by
      rw [← Real.exp_add]; simp
    calc -beta * Real.exp (-beta * s) *
            (psiF 0 x + ∫ tau in (0 : ℝ)..s, a0 tau * Real.exp (beta * tau)) +
          Real.exp (-beta * s) * (a0 s * Real.exp (beta * s))
        = -beta * F0 s + a0 s * (Real.exp (-beta * s) * Real.exp (beta * s)) := by
            dsimp [F0]; ring
      _ = -beta * F0 s + a0 s := by rw [hexp_cancel, mul_one]

/-- Time derivatives at $t > 0$ for any admissible global solution $(\psi^F, \psi^G) \in S$ of
the memory integral system with exponential survival $\pi(s) = \exp(-\beta s)$:
$\partial_t \psi^F = -\beta \psi^F + a$, $\partial_t \psi^G = -a$, and
$\partial_t (\psi^F + \psi^G) = -\beta \psi^F$. -/
theorem hasDerivAt_memory_exp_firing_eq_neg_mul_sub_deriv_green
    {μ : Measure X} [IsFiniteMeasure μ] {W : ℝ → X → X → ℝ} {M psiF0 psiG0 : X → ℝ}
    {psiF psiG : ℝ → X → ℝ} {W_bar beta t : ℝ} {x : X} (hM_bdd : BddAbove (Set.range M))
    (hW_bounds : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y ∧ W t x y ≤ W_bar)
    (hW_cont : ∀ x y, ContinuousOn (fun t ↦ W t x y) (Ici 0))
    (hW_meas : ∀ t ≥ 0, Measurable (fun p : X × X ↦ W t p.1 p.2))
    (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG)
    (hSol : IsMemoryIntegralSolution μ W (fun s ↦ Real.exp (-beta * s)) psiF0 psiG0 psiF psiG)
    (ht : 0 < t) :
    HasDerivAt (fun s ↦ psiF s x)
      (-beta * psiF t x + fireSpreadingFlux μ psiG W psiF t x) t ∧
    HasDerivAt (fun s ↦ psiG s x) (-fireSpreadingFlux μ psiG W psiF t x) t ∧
    HasDerivAt (fun s ↦ psiF s x + psiG s x) (-beta * psiF t x) t := by
  obtain ⟨F0, G0, hFG_eq, hFG_d⟩ := exists_memory_exp_clamped_ext
    (continuousOn_fireSpreadingFlux_of_bddAbove_M (μ := μ) (x := x)
      hM_bdd hW_bounds hW_cont hW_meas hS) hSol
  have hF_ev : (fun s ↦ psiF s x) =ᶠ[𝓝 t] F0 := by
    filter_upwards [Ici_mem_nhds ht] with s hs using ((hFG_eq s hs).1).symm
  have hG_ev : (fun s ↦ psiG s x) =ᶠ[𝓝 t] G0 := by
    filter_upwards [Ici_mem_nhds ht] with s hs using ((hFG_eq s hs).2).symm
  have hF_deriv := ((hFG_d t).1.congr_of_eventuallyEq hF_ev).congr_deriv
    (by rw [(hFG_eq t ht.le).1, max_eq_right ht.le])
  have hG_deriv := ((hFG_d t).2.congr_of_eventuallyEq hG_ev).congr_deriv
    (by rw [max_eq_right ht.le])
  exact ⟨hF_deriv, hG_deriv, by convert hF_deriv.add hG_deriv using 1; ring⟩

/-- Integral active-density balance for exponential survival $\pi(s) = \exp(-\beta s)$ without
assuming time-continuity of $W$: for every admissible global solution $(\psi^F, \psi^G) \in S$
with bounded jointly measurable kernel $W$ and every $t \ge 0$,
$\psi^F(t, \mathbf{x}) + \psi^G(t, \mathbf{x}) = \psi^F(0, \mathbf{x}) + \psi^G(0, \mathbf{x}) -
\beta \int_0^t \psi^F(\tau, \mathbf{x})\,d\tau$. -/
theorem memory_exp_sum_eq_initial_sub_integral {μ : Measure X} [IsFiniteMeasure μ]
    {W : ℝ → X → X → ℝ} {M psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ} {W_bar beta t : ℝ} {x : X}
    (hM_bdd : BddAbove (Set.range M)) (hW_bounds : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y ∧ W t x y ≤ W_bar)
    (hW_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2))
    (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG)
    (hSol : IsMemoryIntegralSolution μ W (fun s ↦ Real.exp (-beta * s)) psiF0 psiG0 psiF psiG)
    (ht : 0 ≤ t) :
    psiF t x + psiG t x = psiF 0 x + psiG 0 x - beta * ∫ tau in (0 : ℝ)..t, psiF tau x := by
  let M_bar : ℝ := sSup (insert (0 : ℝ) (Set.range M))
  have hM_nn : 0 ≤ M_bar := le_csSup (hM_bdd.insert 0) (Set.mem_insert 0 _)
  have hM_le : ∀ y, M y ≤ M_bar := fun y ↦
    le_csSup (hM_bdd.insert 0) (Set.mem_insert_of_mem 0 ⟨y, rfl⟩)
  have hW_nn : 0 ≤ W_bar := (hW_bounds 0 le_rfl x x).1.trans (hW_bounds 0 le_rfl x x).2
  let a : ℝ → ℝ := fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x
  let a0 : ℝ → ℝ := fun tau ↦ fireSpreadingFlux μ psiG W psiF (max 0 tau) x
  have ha0_meas : Measurable a0 :=
    (measurable_uncurry_fireSpreadingFlux_max_zero (μ := μ) hS hW_meas).comp
      (measurable_id.prodMk measurable_const)
  have ha_int : IntervalIntegrable a volume 0 t :=
    intervalIntegrable_fireSpreadingFlux_of_admissible hS hM_le hW_bounds hW_meas x ht
  have ha_bound : ∀ tau ≥ 0, |a tau| ≤ M_bar * (M_bar * (μ univ).toReal * W_bar) := by
    intro tau htau
    have hnn := fireSpreadingFlux_nonneg (μ := μ) (hS.bounds_G tau htau x).1
      (fun y ↦ (hW_bounds tau htau x y).1) (fun y ↦ (hS.bounds_F tau htau y).1)
    rw [abs_of_nonneg hnn]
    have hle := fireSpreadingFlux_le_mul (μ := μ) (hS.bounds_G tau htau x).1
      (fun y ↦ hW_bounds tau htau x y)
      (fun y ↦ ⟨(hS.bounds_F tau htau y).1, (hS.bounds_F tau htau y).2.trans (hM_le y)⟩)
    exact hle.trans (mul_le_mul_of_nonneg_right
      ((hS.bounds_G tau htau x).2.trans (hM_le x)) (by positivity))
  have hexp_ftc : ∀ c d : ℝ,
      ∫ s in c..d, beta * Real.exp (-beta * (s - c)) = 1 - Real.exp (-beta * (d - c)) := by
    intro c d
    have hd : ∀ s ∈ uIcc c d,
        HasDerivAt (fun u ↦ -Real.exp (-beta * (u - c)))
          (beta * Real.exp (-beta * (s - c))) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun u ↦ -beta * (u - c)) (-beta) s := by
        simpa using ((hasDerivAt_id s).sub_const c).const_mul (-beta)
      convert h1.exp.neg using 1; ring
    have hint : IntervalIntegrable (fun s ↦ beta * Real.exp (-beta * (s - c))) volume c d :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable c d
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; simp; ring
  let g : ℝ × ℝ → ℝ := fun p ↦
    if p.2 < p.1 then a0 p.2 * (beta * Real.exp (-beta * (p.1 - p.2))) else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((ha0_meas.comp measurable_snd).mul (measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_fst.sub measurable_snd)))))
      measurable_const
  let ν : Measure ℝ := volume.restrict (Ioc 0 t)
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hg_int : Integrable g (ν.prod ν) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable
      (M_bar * (M_bar * (μ univ).toReal * W_bar) * (|beta| * Real.exp (|beta| * t))) ?_
    have hprod_eq : ν.prod ν = (volume.prod volume).restrict (Ioc 0 t ×ˢ Ioc 0 t) := by
      rw [Measure.prod_restrict]
    rw [hprod_eq]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_
    dsimp [g]
    split_ifs with hlt
    · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |a0 p.2| ≤ M_bar * (M_bar * (μ univ).toReal * W_bar) := by
        dsimp [a0]; rw [max_eq_right hp.2.1.le]; exact ha_bound p.2 hp.2.1.le
      have hdiff_nn : 0 ≤ p.1 - p.2 := sub_nonneg.mpr hlt.le
      have hdiff_le : p.1 - p.2 ≤ t := by linarith [hp.1.2, hp.2.1]
      have hexp_le : Real.exp (-beta * (p.1 - p.2)) ≤ Real.exp (|beta| * t) := by
        refine Real.exp_le_exp.mpr ?_
        calc -beta * (p.1 - p.2) ≤ |-beta * (p.1 - p.2)| := le_abs_self _
          _ = |beta| * (p.1 - p.2) := by rw [abs_mul, abs_neg, abs_of_nonneg hdiff_nn]
          _ ≤ |beta| * t := mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
      have h2 : |beta| * Real.exp (-beta * (p.1 - p.2)) ≤ |beta| * Real.exp (|beta| * t) :=
        mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    · rw [abs_zero]; positivity
  have hfub := MeasureTheory.integral_integral_swap (f := fun s tau ↦ g (s, tau)) hg_int
  have hlhs : (∫ s, ∫ tau, g (s, tau) ∂ν ∂ν) =
      beta * ∫ s in (0 : ℝ)..t,
        memorySurvivingIgnited μ psiG W psiF (fun u ↦ Real.exp (-beta * u)) s x := by
    rw [intervalIntegral.integral_of_le ht, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hinner : (∫ tau in Ioc 0 t, g (s, tau)) =
        ∫ tau in Ioc 0 t, (Iio s).indicator
          (fun tau ↦ a0 tau * (beta * Real.exp (-beta * (s - tau)))) tau :=
      setIntegral_congr_fun measurableSet_Ioc fun tau _ ↦ by
        by_cases hlt : tau < s <;> simp [g, hlt]
    rw [hinner, setIntegral_indicator measurableSet_Iio]
    have hset : Ioc 0 t ∩ Iio s = Ioo 0 s := by
      ext tau; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans hs.2⟩, h.2⟩⟩
    rw [hset, ← integral_Ioc_eq_integral_Ioo, memorySurvivingIgnited_def,
      intervalIntegral.integral_of_le hs.1.le, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun tau htau ↦ ?_
    dsimp [a0, a]; rw [max_eq_right htau.1.le]; ring
  have hrhs : (∫ tau, ∫ s, g (s, tau) ∂ν ∂ν) =
      cumulativeIgnitedDensity μ psiG W psiF t x -
        memorySurvivingIgnited μ psiG W psiF (fun u ↦ Real.exp (-beta * u)) t x := by
    have hinner : ∀ tau ∈ Ioc 0 t,
        (∫ s in Ioc 0 t, g (s, tau)) = a tau * (1 - Real.exp (-beta * (t - tau))) := by
      intro tau htau
      have h1 : (∫ s in Ioc 0 t, g (s, tau)) =
          ∫ s in Ioc 0 t, (Ioi tau).indicator
            (fun s ↦ a0 tau * (beta * Real.exp (-beta * (s - tau)))) s :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
          by_cases hlt : tau < s <;> simp [g, hlt]
      rw [h1, setIntegral_indicator measurableSet_Ioi]
      have hset : Ioc 0 t ∩ Ioi tau = Ioc tau t := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨htau.1.trans h.1, h.2⟩, h.1⟩⟩
      rw [hset, ← intervalIntegral.integral_of_le htau.2, intervalIntegral.integral_const_mul,
        hexp_ftc tau t]
      dsimp [a0, a]; rw [max_eq_right htau.1.le]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le ht]
    have hexp_cont : Continuous (fun tau ↦ Real.exp (-beta * (t - tau))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have ha_exp_int : IntervalIntegrable (fun tau ↦ a tau * Real.exp (-beta * (t - tau)))
        volume 0 t := ha_int.mul_continuousOn hexp_cont.continuousOn
    have hsub : (∫ tau in (0 : ℝ)..t, a tau * (1 - Real.exp (-beta * (t - tau)))) =
        ∫ tau in (0 : ℝ)..t, (a tau - a tau * Real.exp (-beta * (t - tau))) :=
      intervalIntegral.integral_congr fun tau _ ↦ by ring
    rw [hsub, intervalIntegral.integral_sub ha_int ha_exp_int,
      cumulativeIgnitedDensity_def, memorySurvivingIgnited_def]
  have hsplit_F : (∫ s in (0 : ℝ)..t, psiF s x) =
      (∫ s in (0 : ℝ)..t, psiF 0 x * Real.exp (-beta * s)) +
      ∫ s in (0 : ℝ)..t,
        memorySurvivingIgnited μ psiG W psiF (fun u ↦ Real.exp (-beta * u)) s x := by
    have h1_int : IntervalIntegrable (fun s ↦ psiF 0 x * Real.exp (-beta * s)) volume 0 t :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 t
    have hF_int : IntervalIntegrable (fun s ↦ psiF s x) volume 0 t :=
      ContinuousOn.intervalIntegrable_of_nonneg (hS.continuousOn_F x) le_rfl ht
    have h2_int : IntervalIntegrable
        (fun s ↦ memorySurvivingIgnited μ psiG W psiF (fun u ↦ Real.exp (-beta * u)) s x)
        volume 0 t :=
      (hF_int.sub h1_int).congr fun s hs ↦ by
        rw [uIoc_of_le ht] at hs
        linarith [hSol.eq_F s hs.1.le x]
    rw [← intervalIntegral.integral_add h1_int h2_int]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    exact hSol.eq_F s hs.1 x
  have hterm1 : beta * (∫ s in (0 : ℝ)..t, psiF 0 x * Real.exp (-beta * s)) =
      psiF 0 x * (1 - Real.exp (-beta * t)) := by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm beta (psiF 0 x), mul_assoc,
      ← intervalIntegral.integral_const_mul]
    have hcongr : (∫ s in (0 : ℝ)..t, beta * Real.exp (-beta * s)) =
        ∫ s in (0 : ℝ)..t, beta * Real.exp (-beta * (s - 0)) := by
      simp
    rw [hcongr, hexp_ftc 0 t, sub_zero]
  have hterm2 : beta * (∫ s in (0 : ℝ)..t,
      memorySurvivingIgnited μ psiG W psiF (fun u ↦ Real.exp (-beta * u)) s x) =
      cumulativeIgnitedDensity μ psiG W psiF t x -
        memorySurvivingIgnited μ psiG W psiF (fun u ↦ Real.exp (-beta * u)) t x := by
    rw [← hlhs, hfub, hrhs]
  have hF_t := hSol.eq_F t ht x
  have hG_t := hSol.eq_G t ht x
  rw [hsplit_F, mul_add, hterm1, hterm2]
  linarith

/-- Total active-density dissipation rate $\partial_t (\psi^F + \psi^G) = -\beta \psi^F$ at
$t > 0$ for any admissible global solution $(\psi^F, \psi^G) \in S$ with
$\pi(s) = \exp(-\beta s)$ and bounded jointly measurable kernel $W$ (without assuming
time-continuity of $W$). -/
theorem hasDerivAt_memory_exp_sum_eq_neg_mul {μ : Measure X} [IsFiniteMeasure μ]
    {W : ℝ → X → X → ℝ} {M psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ} {W_bar beta t : ℝ} {x : X}
    (hM_bdd : BddAbove (Set.range M)) (hW_bounds : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y ∧ W t x y ≤ W_bar)
    (hW_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2))
    (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG)
    (hSol : IsMemoryIntegralSolution μ W (fun s ↦ Real.exp (-beta * s)) psiF0 psiG0 psiF psiG)
    (ht : 0 < t) : HasDerivAt (fun s ↦ psiF s x + psiG s x) (-beta * psiF t x) t := by
  let f0 : ℝ → ℝ := fun s ↦ psiF (max 0 s) x
  have hf0_cont : Continuous f0 :=
    (hS.continuousOn_F x).comp_continuous (continuous_const.max continuous_id)
      fun s ↦ le_max_left 0 s
  have hint_d : HasDerivAt (fun s ↦ ∫ tau in (0 : ℝ)..s, f0 tau) (f0 t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf0_cont.intervalIntegrable 0 t)
      (hf0_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf0_cont.continuousAt
  have hbal_d : HasDerivAt (fun s ↦ psiF 0 x + psiG 0 x - beta * ∫ tau in (0 : ℝ)..s, f0 tau)
      (-beta * psiF t x) t := by
    have hd := (hint_d.const_mul beta).const_sub (psiF 0 x + psiG 0 x)
    refine hd.congr_deriv ?_
    dsimp [f0]; rw [max_eq_right ht.le]; ring
  refine hbal_d.congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds ht] with s hs
  rw [memory_exp_sum_eq_initial_sub_integral hM_bdd hW_bounds hW_meas hS hSol hs]
  congr 2
  refine intervalIntegral.integral_congr fun tau htau ↦ ?_
  rw [uIcc_of_le hs] at htau
  dsimp [f0]; rw [max_eq_right htau.1]

private lemma memory_exp_decay_bundle {μ : Measure X} [IsFiniteMeasure μ]
    {W : ℝ → X → X → ℝ} {M psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ} {W_bar beta : ℝ} {x : X}
    (hbeta : 0 < beta) (hM_bdd : BddAbove (Set.range M))
    (hW_bounds : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y ∧ W t x y ≤ W_bar)
    (hW_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2))
    (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG)
    (hSol : IsMemoryIntegralSolution μ W (fun s ↦ Real.exp (-beta * s)) psiF0 psiG0 psiF psiG) :
    (∃ L ≥ 0, Tendsto (fun t ↦ psiF t x + psiG t x) atTop (𝓝 L)) ∧
      Tendsto (fun t ↦ psiF t x) atTop (𝓝 0) := by
  have hconst_div : Tendsto (fun t : ℝ ↦ ∫ _ in (0 : ℝ)..t, beta) atTop atTop :=
    (Tendsto.const_mul_atTop hbeta tendsto_id).congr fun t ↦ by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]; rfl
  have hstep : ∀ ⦃t1 t2 : ℝ⦄, 0 ≤ t1 → t1 ≤ t2 →
      psiF t2 x + psiG t2 x ≤ psiF t1 x + psiG t1 x - ∫ tau in t1..t2, beta * psiF tau x := by
    intro t1 t2 ht1 hle
    have h1 := memory_exp_sum_eq_initial_sub_integral (x := x) hM_bdd hW_bounds hW_meas
      hS hSol ht1
    have h2 := memory_exp_sum_eq_initial_sub_integral (x := x) hM_bdd hW_bounds hW_meas
      hS hSol (ht1.trans hle)
    have hi1 := ContinuousOn.intervalIntegrable_of_nonneg (hS.continuousOn_F x) le_rfl ht1
    have hi2 := ContinuousOn.intervalIntegrable_of_nonneg (hS.continuousOn_F x)
      ht1 (ht1.trans hle)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at h2
    rw [intervalIntegral.integral_const_mul]; linarith
  have hres := tendsto_zero_of_nonneg_of_sum_sub_integral_le
    (fun t ht ↦ (hS.bounds_F t ht x).1) (fun t ht ↦ (hS.bounds_G t ht x).1)
    (hS.continuousOn_F x) (hS.antitoneOn_G x) (fun _ _ ↦ hbeta.le)
    (fun _ _ ↦ intervalIntegrable_const) hconst_div hstep
  exact ⟨hres.1, hres.2.2⟩

/-- For $\beta > 0$ and any admissible global solution $(\psi^F, \psi^G) \in S$ of the memory
integral system with survival $\pi(s) = \exp(-\beta s)$, the total active density
$\psi^F(t, \mathbf{x}) + \psi^G(t, \mathbf{x})$ converges as $t \to \infty$ to a finite
nonnegative limit $L(\mathbf{x}) \ge 0$. -/
theorem exists_tendsto_memory_exp_sum_atTop {μ : Measure X} [IsFiniteMeasure μ]
    {W : ℝ → X → X → ℝ} {M psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ} {W_bar beta : ℝ}
    (hbeta : 0 < beta) (hM_bdd : BddAbove (Set.range M))
    (hW_bounds : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y ∧ W t x y ≤ W_bar)
    (hW_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2))
    (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG)
    (hSol : IsMemoryIntegralSolution μ W (fun s ↦ Real.exp (-beta * s)) psiF0 psiG0 psiF psiG)
    (x : X) : ∃ L ≥ 0, Tendsto (fun t ↦ psiF t x + psiG t x) atTop (𝓝 L) :=
  (memory_exp_decay_bundle hbeta hM_bdd hW_bounds hW_meas hS hSol).1

/-- Asymptotic extinction of firing trees in the memory model with exponential survival
$\pi(t) = \exp(-\beta t)$ ($\beta > 0$): for every admissible global solution
$(\psi^F, \psi^G) \in S$ and every $\mathbf{x} \in X$,
$\lim_{t \to \infty} \psi^F(t, \mathbf{x}) = 0$. -/
theorem tendsto_memory_exp_firing_atTop_nhds_zero {μ : Measure X} [IsFiniteMeasure μ]
    {W : ℝ → X → X → ℝ} {M psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ} {W_bar beta : ℝ}
    (hbeta : 0 < beta) (hM_bdd : BddAbove (Set.range M))
    (hW_bounds : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y ∧ W t x y ≤ W_bar)
    (hW_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2))
    (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG)
    (hSol : IsMemoryIntegralSolution μ W (fun s ↦ Real.exp (-beta * s)) psiF0 psiG0 psiF psiG) :
    ∀ x, Tendsto (fun t ↦ psiF t x) atTop (𝓝 0) := fun _ ↦
  (memory_exp_decay_bundle hbeta hM_bdd hW_bounds hW_meas hS hSol).2

/-- Asymptotic vanishing of the total active-density time derivative in the memory model with
exponential survival $\pi(t) = \exp(-\beta t)$ ($\beta > 0$): for every admissible global solution
$(\psi^F, \psi^G) \in S$ and every $\mathbf{x} \in X$,
$\lim_{t \to \infty} \partial_t (\psi^F(t, \mathbf{x}) + \psi^G(t, \mathbf{x})) = 0$. -/
theorem tendsto_memory_exp_sum_deriv_atTop_nhds_zero {μ : Measure X} [IsFiniteMeasure μ]
    {W : ℝ → X → X → ℝ} {M psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ} {W_bar beta : ℝ}
    (hbeta : 0 < beta) (hM_bdd : BddAbove (Set.range M))
    (hW_bounds : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y ∧ W t x y ≤ W_bar)
    (hW_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2))
    (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG)
    (hSol : IsMemoryIntegralSolution μ W (fun s ↦ Real.exp (-beta * s)) psiF0 psiG0 psiF psiG) :
    ∀ x, Tendsto (fun t ↦ deriv (fun s ↦ psiF s x + psiG s x) t) atTop (𝓝 0) := fun x ↦ by
  have hF_lim := tendsto_memory_exp_firing_atTop_nhds_zero hbeta hM_bdd hW_bounds
    hW_meas hS hSol x
  refine (show Tendsto (fun t ↦ -beta * psiF t x) atTop (𝓝 0) by
    simpa using hF_lim.const_mul (-beta)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (hasDerivAt_memory_exp_sum_eq_neg_mul hM_bdd hW_bounds
    hW_meas hS hSol ht).deriv.symm

/-- Direct specialization of asymptotic firing-density decay to the canonical global solution
`memoryGlobalSolF hg` constructed from `MemoryGlobalAssumptions` for exponential survival
$\pi(s) = \exp(-\beta s)$ with $\beta > 0$. -/
theorem tendsto_memoryGlobalSolF_exp_atTop_nhds_zero
    {μ : Measure X} {W : ℝ → X → X → ℝ} {M : X → ℝ} {M_bar W_bar beta : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W (fun s ↦ Real.exp (-beta * s)) M M_bar W_bar psiF0 psiG0)
    (hbeta : 0 < beta) :
    ∀ x, Tendsto (fun t ↦ memoryGlobalSolF hg t x) atTop (𝓝 0) := by
  have : IsFiniteMeasure μ := hg.isFiniteMeasure
  have hM_bdd : BddAbove (Set.range M) := ⟨M_bar, by rintro _ ⟨y, rfl⟩; exact hg.M_le y⟩
  exact tendsto_memory_exp_firing_atTop_nhds_zero hbeta hM_bdd hg.W_bounds hg.W_meas
    (memoryGlobalSol_admissible hg) (memoryGlobalSol_isSolution hg)

end MemoryExponentialAsymptotics

/-! ### 3. Memoryless Model Asymptotic Decay -/

section MemorylessAsymptotics

variable {X : Type*} [MeasurableSpace X]

private lemma intervalIntegrable_fireSpreadingFlux_memoryless
    {μ : Measure X} [IsFiniteMeasure μ] {W : ℝ → X → X → ℝ} {psiF psiG : ℝ → X → ℝ}
    {W_bar : ℝ} {x : X} (hW_nn : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y)
    (hW_le : ∀ t ≥ 0, ∀ x y, W t x y ≤ W_bar)
    (hW_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2))
    (hF_cont : ∀ y, ContinuousOn (fun t ↦ psiF t y) (Ici 0))
    (hG_cont : ContinuousOn (fun t ↦ psiG t x) (Ici 0))
    (hF_meas : ∀ t ≥ 0, Measurable (psiF t)) (hF_nn : ∀ t ≥ 0, ∀ y, 0 ≤ psiF t y)
    (hF_bdd : BddAbove {v : ℝ | ∃ t ≥ 0, ∃ y : X, psiF t y = v}) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 t := by
  let B_F : ℝ := sSup (insert (0 : ℝ) {v : ℝ | ∃ s ≥ 0, ∃ y : X, psiF s y = v})
  have hF_le : ∀ s ≥ 0, ∀ y, psiF s y ≤ B_F := fun s hs y ↦
    le_csSup (hF_bdd.insert 0) (Set.mem_insert_of_mem 0 ⟨s, hs, y, rfl⟩)
  let F0 : ℝ → X → ℝ := fun tau y ↦ psiF (max 0 tau) y
  have hF0_meas : ∀ tau, Measurable (fun y ↦ F0 tau y) :=
    fun tau ↦ hF_meas (max 0 tau) (le_max_left 0 tau)
  have hF0_joint : Measurable (fun p : ℝ × X ↦ F0 p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun y ↦ (hF_cont y).comp_continuous (continuous_const.max continuous_id)
        fun tau ↦ le_max_left 0 tau) hF0_meas
  have hW_slice : Measurable (fun p : ℝ × X ↦ W p.1 x p.2) :=
    hW_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hint_meas : Measurable (fun tau ↦ ∫ y, W tau x y * F0 tau y ∂μ) :=
    (((hW_slice.mul hF0_joint).stronglyMeasurable).integral_prod_right' (ν := μ)).measurable
  have hW_bar_nn : 0 ≤ W_bar := (hW_nn 0 le_rfl x x).trans (hW_le 0 le_rfl x x)
  have hint_int : IntervalIntegrable (fun tau ↦ ∫ y, W tau x y * psiF tau y ∂μ) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    refine (IntegrableOn.of_bound measure_Icc_lt_top hint_meas.aestronglyMeasurable
      (μ.real Set.univ * (W_bar * B_F)) ?_).congr_fun
      (fun tau htau ↦ integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp [F0]; rw [max_eq_right htau.1])) measurableSet_Icc
    filter_upwards [ae_restrict_mem measurableSet_Icc] with tau htau
    have hF0_tau : ∀ y, F0 tau y = psiF tau y := fun y ↦ by dsimp [F0]; rw [max_eq_right htau.1]
    have hslice_meas : Measurable (fun y ↦ W tau x y * F0 tau y) :=
      (hW_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
        (hF0_meas tau)
    have hslice_int : Integrable (fun y ↦ W tau x y * F0 tau y) μ :=
      Integrable.of_bound hslice_meas.aestronglyMeasurable (W_bar * B_F)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [hF0_tau y, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (hW_nn tau htau.1 x y) (hF_nn tau htau.1 y))]
          exact mul_le_mul (hW_le tau htau.1 x y) (hF_le tau htau.1 y)
            (hF_nn tau htau.1 y) hW_bar_nn)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y ↦ by
      rw [hF0_tau y]; exact mul_nonneg (hW_nn tau htau.1 x y) (hF_nn tau htau.1 y))]
    calc ∫ y, W tau x y * F0 tau y ∂μ
        ≤ ∫ _, W_bar * B_F ∂μ :=
          integral_mono hslice_int (integrable_const _) fun y ↦ by
            rw [hF0_tau y]
            exact mul_le_mul (hW_le tau htau.1 x y) (hF_le tau htau.1 y)
              (hF_nn tau htau.1 y) hW_bar_nn
      _ = μ.real Set.univ * (W_bar * B_F) := by rw [integral_const, smul_eq_mul]
  exact (hint_int.continuousOn_mul
    (hG_cont.mono (uIcc_subset_Ici_of_nonneg le_rfl ht))).congr
    fun tau _ ↦ (fireSpreadingFlux_eq_mul_integral μ psiG W psiF tau x).symm

/-- Asymptotic decay of firing trees in the memoryless model under a non-integrable burning rate
$\int_0^t \alpha(\tau, \mathbf{x})\,d\tau \to +\infty$: for any time-continuous, spatially
measurable, bounded non-negative solution $(\psi^F, \psi^G)$ of the memoryless integral system on
$[0, \infty)$ with bounded jointly measurable kernel $W \ge 0$ and locally interval-integrable
rate $\alpha(\cdot, \mathbf{x}) \ge 0$ whose cumulative integral diverges at $+\infty$,
$\lim_{t \to \infty} \psi^F(t, \mathbf{x}) = 0$. -/
theorem tendsto_memoryless_firing_atTop_nhds_zero_of_integral_atTop
    {μ : Measure X} [IsFiniteMeasure μ] {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ}
    {psiF psiG : ℝ → X → ℝ} {W_bar : ℝ} {x : X}
    (hW_nn : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y) (hW_le : ∀ t ≥ 0, ∀ x y, W t x y ≤ W_bar)
    (hW_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2))
    (hF_cont : ∀ y, ContinuousOn (fun t ↦ psiF t y) (Ici 0))
    (hG_cont : ContinuousOn (fun t ↦ psiG t x) (Ici 0))
    (hF_meas : ∀ t ≥ 0, Measurable (psiF t))
    (hF_nn : ∀ t ≥ 0, ∀ y, 0 ≤ psiF t y) (hG_nn : ∀ t ≥ 0, 0 ≤ psiG t x)
    (hF_bdd : BddAbove {v : ℝ | ∃ t ≥ 0, ∃ y : X, psiF t y = v})
    (halpha_nn : ∀ t ≥ 0, 0 ≤ alpha t x)
    (halpha_int : ∀ t ≥ 0, IntervalIntegrable (fun tau ↦ alpha tau x) volume 0 t)
    (halpha_div : Tendsto (fun t ↦ ∫ tau in (0 : ℝ)..t, alpha tau x) atTop atTop)
    (hF_eq : ∀ t ≥ 0, psiF t x = psiF 0 x - burntDensity alpha psiF t x +
      cumulativeIgnitedDensity μ psiG W psiF t x)
    (hG_eq : ∀ t ≥ 0, psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x) :
    Tendsto (fun t ↦ psiF t x) atTop (𝓝 0) := by
  have ha_int : ∀ t ≥ 0, IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 t := fun _ ht ↦
    intervalIntegrable_fireSpreadingFlux_memoryless hW_nn hW_le hW_meas hF_cont hG_cont hF_meas
      hF_nn hF_bdd ht
  have hI_mono : MonotoneOn (fun t ↦ cumulativeIgnitedDensity μ psiG W psiF t x) (Ici 0) :=
    monotoneOn_cumulativeIgnitedDensity hG_nn (fun s hs y ↦ hW_nn s hs x y) hF_nn ha_int
  have hG_ant : AntitoneOn (fun t ↦ psiG t x) (Ici 0) := fun t1 ht1 t2 ht2 hle ↦ by
    dsimp only; rw [hG_eq t1 ht1, hG_eq t2 ht2]; linarith [hI_mono ht1 ht2 hle]
  have hbal : ∀ ⦃t1 t2 : ℝ⦄, 0 ≤ t1 → t1 ≤ t2 →
      psiF t2 x + psiG t2 x ≤ psiF t1 x + psiG t1 x - ∫ tau in t1..t2, alpha tau x * psiF tau x :=
    fun t1 t2 ht1 hle ↦ by
      have ht2 : 0 ≤ t2 := ht1.trans hle
      have hb1 := (halpha_int t1 ht1).mul_continuousOn
        ((hF_cont x).mono (uIcc_subset_Ici_of_nonneg le_rfl ht1))
      have hb2 := ((halpha_int t2 ht2).mono_set (by
        rw [uIcc_of_le hle, uIcc_of_le ht2]; exact Icc_subset_Icc ht1 le_rfl)).mul_continuousOn
        ((hF_cont x).mono (uIcc_subset_Ici_of_nonneg ht1 ht2))
      have hsplit : burntDensity alpha psiF t2 x =
          burntDensity alpha psiF t1 x + ∫ tau in t1..t2, alpha tau x * psiF tau x := by
        rw [burntDensity_def, burntDensity_def]
        exact (intervalIntegral.integral_add_adjacent_intervals hb1 hb2).symm
      linarith [hF_eq t1 ht1, hG_eq t1 ht1, hF_eq t2 ht2, hG_eq t2 ht2, hsplit]
  exact (tendsto_zero_of_nonneg_of_sum_sub_integral_le
    (fun t ht ↦ hF_nn t ht x) hG_nn (hF_cont x) hG_ant halpha_nn halpha_int halpha_div hbal).2.2

private lemma tendsto_integral_atTop_of_lower_bound {r : ℝ → ℝ} {beta : ℝ}
    (hbeta : 0 < beta) (hr_ge : ∀ t ≥ 0, beta ≤ r t)
    (hr_int : ∀ t ≥ 0, IntervalIntegrable r volume 0 t) :
    Tendsto (fun t ↦ ∫ tau in (0 : ℝ)..t, r tau) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hbeta tendsto_id)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [id_eq]
  rw [show beta * t = ∫ _ in (0 : ℝ)..t, beta by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] ]
  exact intervalIntegral.integral_mono_on ht intervalIntegrable_const (hr_int t ht)
    fun tau htau ↦ hr_ge tau htau.1

/-- Asymptotic decay of firing trees in the memoryless model for any locally interval-integrable
burning rate uniformly bounded below by $\alpha(t, \mathbf{x}) \ge \beta > 0$:
$\lim_{t \to \infty} \psi^F(t, \mathbf{x}) = 0$. -/
theorem tendsto_memoryless_firing_atTop_nhds_zero {μ : Measure X} [IsFiniteMeasure μ]
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF psiG : ℝ → X → ℝ} {W_bar beta : ℝ} {x : X}
    (hbeta : 0 < beta) (hW_nn : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y)
    (hW_le : ∀ t ≥ 0, ∀ x y, W t x y ≤ W_bar)
    (hW_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2))
    (hF_cont : ∀ y, ContinuousOn (fun t ↦ psiF t y) (Ici 0))
    (hG_cont : ContinuousOn (fun t ↦ psiG t x) (Ici 0)) (hF_meas : ∀ t ≥ 0, Measurable (psiF t))
    (hF_nn : ∀ t ≥ 0, ∀ y, 0 ≤ psiF t y) (hG_nn : ∀ t ≥ 0, 0 ≤ psiG t x)
    (hF_bdd : BddAbove {v : ℝ | ∃ t ≥ 0, ∃ y : X, psiF t y = v})
    (halpha_ge : ∀ t ≥ 0, beta ≤ alpha t x)
    (halpha_int : ∀ t ≥ 0, IntervalIntegrable (fun tau ↦ alpha tau x) volume 0 t)
    (hF_eq : ∀ t ≥ 0, psiF t x = psiF 0 x - burntDensity alpha psiF t x +
      cumulativeIgnitedDensity μ psiG W psiF t x)
    (hG_eq : ∀ t ≥ 0, psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x) :
    Tendsto (fun t ↦ psiF t x) atTop (𝓝 0) :=
  tendsto_memoryless_firing_atTop_nhds_zero_of_integral_atTop
    hW_nn hW_le hW_meas hF_cont hG_cont hF_meas hF_nn hG_nn hF_bdd
    (fun t ht ↦ hbeta.le.trans (halpha_ge t ht)) halpha_int
    (tendsto_integral_atTop_of_lower_bound hbeta halpha_ge halpha_int) hF_eq hG_eq

/-- Asymptotic decay of firing trees in the constant-rate memoryless model
$\alpha(t, \mathbf{x}) = \beta > 0$: for any time-continuous, spatially measurable, bounded
non-negative solution $(\psi^F, \psi^G)$ on $[0, \infty)$ with bounded jointly measurable kernel
$W \ge 0$, $\lim_{t \to \infty} \psi^F(t, \mathbf{x}) = 0$. -/
theorem tendsto_memoryless_firing_atTop_nhds_zero_of_const_rate
    {μ : Measure X} [IsFiniteMeasure μ] {W : ℝ → X → X → ℝ}
    {psiF psiG : ℝ → X → ℝ} {W_bar beta : ℝ} {x : X} (hbeta : 0 < beta)
    (hW_nn : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y) (hW_le : ∀ t ≥ 0, ∀ x y, W t x y ≤ W_bar)
    (hW_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2))
    (hF_cont : ∀ y, ContinuousOn (fun t ↦ psiF t y) (Ici 0))
    (hG_cont : ContinuousOn (fun t ↦ psiG t x) (Ici 0)) (hF_meas : ∀ t ≥ 0, Measurable (psiF t))
    (hF_nn : ∀ t ≥ 0, ∀ y, 0 ≤ psiF t y) (hG_nn : ∀ t ≥ 0, 0 ≤ psiG t x)
    (hF_bdd : BddAbove {v : ℝ | ∃ t ≥ 0, ∃ y : X, psiF t y = v})
    (hF_eq : ∀ t ≥ 0, psiF t x = psiF 0 x - burntDensity (fun _ _ ↦ beta) psiF t x +
      cumulativeIgnitedDensity μ psiG W psiF t x)
    (hG_eq : ∀ t ≥ 0, psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x) :
    Tendsto (fun t ↦ psiF t x) atTop (𝓝 0) :=
  tendsto_memoryless_firing_atTop_nhds_zero hbeta hW_nn hW_le hW_meas hF_cont hG_cont hF_meas
    hF_nn hG_nn hF_bdd (fun _ _ ↦ le_rfl) (fun _ _ ↦ intervalIntegrable_const) hF_eq hG_eq

private lemma intervalIntegrable_alpha_of_memorylessGlobalAssumptions
    {μ : Measure X} {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {T M W_bar : ℝ} {f g : X → ℝ}
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun tau ↦ alpha tau x) volume 0 t := by
  have hgrid : ∀ n : ℕ, IntervalIntegrable (fun tau ↦ alpha tau x) volume 0 ((n : ℝ) * T) := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℝ) * T = (k : ℝ) * T + T by push_cast; ring]
      exact ih.trans (hg.alpha_intervalIntegrable k x)
  let n := memorylessWindowIndex T t
  have hmem := mem_window_memorylessWindowIndex hg.T_pos ht
  exact ((hgrid n).trans (hg.alpha_intervalIntegrable n x)).mono_set (by
    rw [uIcc_of_le ht, uIcc_of_le (ht.trans hmem.2)]; exact Icc_subset_Icc le_rfl hmem.2)

/-- Direct specialization of memoryless asymptotic decay to `memorylessGlobalSolF hg` under
$\int_0^t \alpha(\tau, \mathbf{x})\,d\tau \to +\infty$ as $t \to \infty$. -/
theorem tendsto_memorylessGlobalSolF_atTop_nhds_zero
    {μ : Measure X} {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {T M W_bar : ℝ} {f g : X → ℝ}
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) {x : X}
    (halpha_div : Tendsto (fun t ↦ ∫ tau in (0 : ℝ)..t, alpha tau x) atTop atTop) :
    Tendsto (fun t ↦ memorylessGlobalSolF hg t x) atTop (𝓝 0) := by
  have : IsFiniteMeasure μ := hg.isFiniteMeasure
  have hF_bdd : BddAbove {v : ℝ | ∃ t ≥ 0, ∃ y : X, memorylessGlobalSolF hg t y = v} :=
    ⟨M, by rintro _ ⟨t, ht, y, rfl⟩; linarith [(memorylessGlobalSol_bounds hg ht y).2.1,
      (memorylessGlobalSol_bounds hg ht y).2.2]⟩
  exact tendsto_memoryless_firing_atTop_nhds_zero_of_integral_atTop hg.W_nonneg hg.W_le hg.W_meas
    (fun y ↦ (memorylessGlobalSol_continuousOn hg y).1) (memorylessGlobalSol_continuousOn hg x).2
    (fun _ ht ↦ (memorylessGlobalSol_measurable hg ht).1)
    (fun _ ht y ↦ (memorylessGlobalSol_bounds hg ht y).1)
    (fun _ ht ↦ (memorylessGlobalSol_bounds hg ht x).2.1) hF_bdd
    (fun s hs ↦ hg.alpha_nonneg s hs x)
    (fun _ ht ↦ intervalIntegrable_alpha_of_memorylessGlobalAssumptions hg x ht) halpha_div
    (fun t ht ↦
      memorylessGlobalSolF_zero hg x ▸ (memorylessGlobalSol_solves_signed_system hg t ht x).1)
    (fun t ht ↦
      memorylessGlobalSolG_zero hg x ▸ (memorylessGlobalSol_solves_signed_system hg t ht x).2)

/-- Corollary for `memorylessGlobalSolF hg` when $\alpha(t, \mathbf{x}) \ge \beta > 0$ for $t \ge
0$. -/
theorem tendsto_memorylessGlobalSolF_atTop_nhds_zero_of_lower_bound
    {μ : Measure X} {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {T M W_bar beta : ℝ} {f g : X → ℝ}
    (hg : MemorylessGlobalAssumptions μ alpha W T M W_bar f g) {x : X} (hbeta : 0 < beta)
    (halpha_ge : ∀ t ≥ 0, beta ≤ alpha t x) :
    Tendsto (fun t ↦ memorylessGlobalSolF hg t x) atTop (𝓝 0) :=
  tendsto_memorylessGlobalSolF_atTop_nhds_zero hg (tendsto_integral_atTop_of_lower_bound hbeta
    halpha_ge (fun _ ht ↦ intervalIntegrable_alpha_of_memorylessGlobalAssumptions hg x ht))

end MemorylessAsymptotics

end Papers.arxiv_2309_00660

end
