module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe and Dan Lascu,
"On the ψ-mixing coefficients of Rényi-type maps", arXiv:2309.12649 (v1),
https://arxiv.org/abs/2309.12649. Original paper copyright (c) 2023 Gabriela Ileana Sebe
and Dan Lascu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_12649.KernelVariation

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# $\psi$-Mixing Coefficients of Rényi-Type Maps (`Theorem \ref{th.4.2}`)

Definitions of the $\psi$-mixing coefficients $\psi_\mu(n)$ and $\psi_{\overline{\rho}_N}(n)$,
boundedness above, and the main mixing bounds and identities (`Theorem \ref{th.4.2}`):

1. **$\psi$-mixing coefficients** (`renyiPsiMixing`, `renyiExtPsiMixing`): definitions of
   $\psi_\mu(n)$ on $(I, \mathcal{B}_I)$ and $\psi_{\overline{\rho}_N}(n)$ on
   $(I^2, \mathcal{B}^2_I)$.
2. **Main bounds and identities (`Theorem \ref{th.4.2}`)**:
   - $\psi_{\rho^t_N}(n) \le \frac{\varepsilon_{N, n} + \varepsilon_{N, n + 1}}{1 -
     \varepsilon_{N, n + 1}}$ for all $t \in I$ and $n \ge 1$
     (`renyiPsiMixing_renyiCondMeasure_le`);
   - $\psi_{\rho_N}(n) = \varepsilon_{N, n}$ for all $n \ge 1$ (`renyiPsiMixing_renyiMeasure_eq`);
   - $\psi_{\overline{\rho}_N}(n) = \psi_{\rho_N}(n) = \varepsilon_{N, n}$ for all $n \ge 1$
     (`renyiExtPsiMixing_eq_renyiPsiMixing`, `renyiExtPsiMixing_eq_renyiFutureError`).

## Main declarations

- `Papers.arxiv_2309_12649.renyiPsiMixing`, `Papers.arxiv_2309_12649.renyiExtPsiMixing`
- `Papers.arxiv_2309_12649.bddAbove_renyiPsiMixing_cond`,
  `Papers.arxiv_2309_12649.bddAbove_renyiPsiMixing_inv`,
  `Papers.arxiv_2309_12649.bddAbove_renyiExtPsiMixing`
- `Papers.arxiv_2309_12649.abs_renyiCondMeasure_real_inter_sub_mul_le`,
  `Papers.arxiv_2309_12649.abs_renyiCondMeasure_real_inter_sub_mul_cond_le`
- `Papers.arxiv_2309_12649.renyiPsiMixing_renyiCondMeasure_le`,
  `Papers.arxiv_2309_12649.renyiPsiMixing_renyiMeasure_eq`,
  `Papers.arxiv_2309_12649.renyiExtPsiMixing_eq_renyiPsiMixing`,
  `Papers.arxiv_2309_12649.renyiExtPsiMixing_eq_renyiFutureError`

## Source correspondence

In `arXiv:2309.12649v1`:
- Section 4, eq. `(4.1)` (lines 787–794) and lines 1110–1122: `renyiPsiMixing`,
  `renyiExtPsiMixing`.
- Section 4, `Theorem \ref{th.4.2}`, eqs. `(4.7)`–`(4.12)` (lines 1025–1149):
  `abs_renyiCondMeasure_real_inter_sub_mul_le`,
  `abs_renyiCondMeasure_real_inter_sub_mul_cond_le`,
  `renyiPsiMixing_renyiCondMeasure_le`, `renyiPsiMixing_renyiMeasure_eq`,
  `renyiExtPsiMixing_eq_renyiPsiMixing`, `renyiExtPsiMixing_eq_renyiFutureError`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2309_12649

private lemma coe_lt_one_of_ne_one {x : I} (hx : x ≠ 1) : (x : ℝ) < 1 :=
  lt_of_le_of_ne x.2.2 fun h ↦ hx (Subtype.ext h)
private lemma zero_le_I (x : I) : (0 : I) ≤ x := Subtype.coe_le_coe.1 x.2.1

/-! ### 1. $\psi$-Mixing Coefficients -/

/-- The $\psi$-mixing coefficients `(4.1)` of the incomplete quotients $(a_n)_{n \in \mathbb{N}_+}$
under a measure $\mu$ on $(I, \mathcal{B}_I)$:
$$\psi_\mu(n) = \sup \left\{ \left|\frac{\mu(A \cap B)}{\mu(A)\mu(B)} - 1\right| :
k \ge 1,\ A \in \mathcal{B}^k_1,\ B \in \mathcal{B}^\infty_{k+n},\ \mu(A) > 0,\ \mu(B) > 0
\right\}.$$ -/
def renyiPsiMixing (N : ℕ) (μ : Measure I) (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (k : ℕ) (A B : Set I), 1 ≤ k ∧
    MeasurableSet[renyiPastSigma N k] A ∧
    MeasurableSet[renyiFutureSigma N (k + n)] B ∧
    0 < μ.real A ∧ 0 < μ.real B ∧
    r = |μ.real (A ∩ B) / (μ.real A * μ.real B) - 1| }
theorem renyiPsiMixing_def (N : ℕ) (μ : Measure I) (n : ℕ) :
    renyiPsiMixing N μ n =
      sSup { r : ℝ | ∃ (k : ℕ) (A B : Set I), 1 ≤ k ∧
        MeasurableSet[renyiPastSigma N k] A ∧
        MeasurableSet[renyiFutureSigma N (k + n)] B ∧
        0 < μ.real A ∧ 0 < μ.real B ∧
        r = |μ.real (A ∩ B) / (μ.real A * μ.real B) - 1| } := by rfl

/-- The $\psi$-mixing coefficients (lines 1115–1122) of the doubly infinite sequence
$(\overline{a}_l)_{l \in \mathbb{Z}}$ of extended incomplete quotients under $\overline{\rho}_N$:
$$\psi_{\overline{\rho}_N}(n) = \sup \left\{
\left|\frac{\overline{\rho}_N(\overline{A} \cap \overline{B})}
{\overline{\rho}_N(\overline{A})\overline{\rho}_N(\overline{B})} - 1\right| :
k \in \mathbb{Z},\ \overline{A} \in \sigma(\overline{a}_l : l \le k),\
\overline{B} \in \sigma(\overline{a}_l : l \ge k + n),\
\overline{\rho}_N(\overline{A}) > 0,\ \overline{\rho}_N(\overline{B}) > 0 \right\}.$$ -/
def renyiExtPsiMixing (N n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (k : ℤ) (A B : Set (I × I)),
    MeasurableSet[renyiExtPastSigma N k] A ∧
    MeasurableSet[renyiExtFutureSigma N (k + (n : ℤ))] B ∧
    0 < (renyiExtMeasure N).real A ∧ 0 < (renyiExtMeasure N).real B ∧
    r = |(renyiExtMeasure N).real (A ∩ B) /
      ((renyiExtMeasure N).real A * (renyiExtMeasure N).real B) - 1| }
theorem renyiExtPsiMixing_def (N n : ℕ) :
    renyiExtPsiMixing N n =
      sSup { r : ℝ | ∃ (k : ℤ) (A B : Set (I × I)),
        MeasurableSet[renyiExtPastSigma N k] A ∧
        MeasurableSet[renyiExtFutureSigma N (k + (n : ℤ))] B ∧
        0 < (renyiExtMeasure N).real A ∧ 0 < (renyiExtMeasure N).real B ∧
        r = |(renyiExtMeasure N).real (A ∩ B) /
          ((renyiExtMeasure N).real A * (renyiExtMeasure N).real B) - 1| } := by rfl

/-! ### 2. Disintegration Bounds and `Theorem \ref{th.4.2}` -/

private lemma hasSum_measureReal_iUnion {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {μ : Measure α} [IsFiniteMeasure μ] {s : ι → Set α} (hs : ∀ i, MeasurableSet (s i))
    (hdisj : Pairwise (Disjoint on s)) :
    HasSum (fun i ↦ μ.real (s i)) (μ.real (⋃ i, s i)) := by
  have hsum_enn : (∑' i, μ (s i)) ≠ ∞ := by
    rw [← measure_iUnion hdisj hs]
    exact measure_ne_top μ _
  have h1 := ENNReal.hasSum_toReal hsum_enn
  have h2 : (∑' i, (μ (s i)).toReal) = μ.real (⋃ i, s i) := by
    rw [measureReal_def, measure_iUnion hdisj hs,
      ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top μ _)]
  simpa [measureReal_def, h2] using h1

private lemma continuous_renyiCondMeasure_real {N : ℕ} (hN : 2 ≤ N)
    {E : Set I} (hE : MeasurableSet E) :
    Continuous fun u : I ↦ (renyiCondMeasure N u).real E := by
  have heq : (fun u : I ↦ (renyiCondMeasure N u).real E) =
      fun u : I ↦ ∫ x in E, renyiIterateDensity N u 0 (x : ℝ) := funext fun u ↦ by
    have := isProbabilityMeasure_renyiCondMeasure hN u
    have h1 := map_iterate_renyiMap_real_eq_integral hN u 0 hE
    simpa [measureReal_def] using h1
  rw [heq]
  refine continuous_iff_continuousAt.2 fun u₀ ↦ ?_
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ : I ↦ (N : ℝ) ^ 2 / ((N : ℝ) - 1) ^ 2) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun u ↦
      (((renyiIterateDensity_continuousOn hN u 0).comp_continuous continuous_subtype_val
        fun x ↦ x.2).continuousOn.aestronglyMeasurable hE)
  · refine Eventually.of_forall fun u ↦ Eventually.of_forall fun x ↦ ?_
    have := isProbabilityMeasure_renyiCondMeasure hN u
    have hmap0 : ((renyiCondMeasure N u).map (renyiState N u 0)) = Measure.dirac u := by
      have hfn : renyiState N u 0 = fun _ ↦ u := funext (renyiState_zero N u)
      rw [hfn, Measure.map_const, measure_univ, one_smul]
    rw [Real.norm_eq_abs, abs_of_nonneg (renyiIterateDensity_nonneg hN u 0 (x : ℝ)),
      renyiIterateDensity_def, hmap0, integral_dirac]
    have hden : ((N : ℝ) - 1) ^ 2 ≤ ((N : ℝ) - (1 - (x : ℝ)) * (1 - (u : ℝ))) ^ 2 := by
      refine pow_le_pow_left₀ (by linarith) ?_ 2
      nlinarith [x.2.1, x.2.2, u.2.1, u.2.2]
    exact div_le_div₀ (by positivity) (by nlinarith [u.2.2]) (by positivity) hden
  · refine Eventually.of_forall fun x ↦ ?_
    have hcont_x : Continuous fun u : I ↦ renyiIterateDensity N u 0 (x : ℝ) := by
      have hfn : (fun u : I ↦ renyiIterateDensity N u 0 (x : ℝ)) =
          fun u : I ↦ (N : ℝ) * ((N : ℝ) - 1 + (u : ℝ)) /
            ((N : ℝ) - (1 - (x : ℝ)) * (1 - (u : ℝ))) ^ 2 := funext fun u ↦ by
        have := isProbabilityMeasure_renyiCondMeasure hN u
        have hmap0 : ((renyiCondMeasure N u).map (renyiState N u 0)) = Measure.dirac u := by
          have hst : renyiState N u 0 = fun _ ↦ u := funext (renyiState_zero N u)
          rw [hst, Measure.map_const, measure_univ, one_smul]
        rw [renyiIterateDensity_def, hmap0, integral_dirac]
      rw [hfn]
      refine (continuous_const.mul (continuous_const.add continuous_subtype_val)).div ?_
        fun u ↦ ?_
      · exact (continuous_const.sub (continuous_const.mul
          (continuous_const.sub continuous_subtype_val))).pow 2
      · have hpos : 0 < (N : ℝ) - (1 - (x : ℝ)) * (1 - (u : ℝ)) := by
          nlinarith [x.2.1, x.2.2, u.2.1, u.2.2]
        exact (pow_pos hpos 2).ne'
    exact hcont_x.tendsto u₀

private lemma integrable_renyiCondMeasure_real {N : ℕ} (hN : 2 ≤ N)
    {E : Set I} (hE : MeasurableSet E) :
    Integrable (fun u : I ↦ (renyiCondMeasure N u).real E) (renyiMeasure N) := by
  have := isProbabilityMeasure_renyiMeasure hN
  exact Integrable.of_bound (continuous_renyiCondMeasure_real hN hE).aestronglyMeasurable 1
    (Eventually.of_forall fun u ↦ by
      have := isProbabilityMeasure_renyiCondMeasure hN u
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)

private lemma isOpenPosMeasure_renyiMeasure {N : ℕ} (hN : 2 ≤ N) :
    Measure.IsOpenPosMeasure (renyiMeasure N) := by
  refine ⟨fun V hV hVne ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  have hc_pos : 0 < renyiDensity N 1 := renyiDensity_pos_of_mem hN (Set.right_mem_Icc.2 zero_le_one)
  have hle_c : ∀ z : I, ENNReal.ofReal (renyiDensity N 1) ≤
      ENNReal.ofReal (renyiDensity N (z : ℝ)) := fun z ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [renyiDensity_def, renyiDensity_def]
    exact div_le_div_of_nonneg_left (inv_nonneg.2 hlog_pos.le) (by linarith [z.2.1])
      (by linarith [z.2.2])
  have hv_vol : (0 : ℝ≥0∞) < (volume : Measure I) V := by
    obtain ⟨U, hU_open, hUV⟩ := isOpen_induced_iff.1 hV
    obtain ⟨x, hx⟩ := hVne
    have hxU : (x : ℝ) ∈ U := by simpa [← hUV] using hx
    obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.1 hU_open (x : ℝ) hxU
    have hV_sub : ((↑) : I → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1 ∩ Metric.ball (x : ℝ) δ) ⊆ V := by
      intro z hz
      rw [← hUV]
      exact hδU hz.2
    have hlen : 0 < ((volume : Measure I)
        (((↑) : I → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1 ∩ Metric.ball (x : ℝ) δ))) := by
      have hsub_int : Set.Ioc (max 0 ((x : ℝ) - δ / 2)) (min 1 ((x : ℝ) + δ / 2)) ⊆
          Set.Icc (0 : ℝ) 1 ∩ Metric.ball (x : ℝ) δ := by
        intro r hr
        refine ⟨⟨(le_max_left _ _).trans hr.1.le, hr.2.trans (min_le_left _ _)⟩, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hr1 : (x : ℝ) - δ / 2 < r := (le_max_right _ _).trans_lt hr.1
        have hr2 : r ≤ (x : ℝ) + δ / 2 := hr.2.trans (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
      have hlt_end : max 0 ((x : ℝ) - δ / 2) < min 1 ((x : ℝ) + δ / 2) := by
        rw [lt_min_iff, max_lt_iff, max_lt_iff]
        exact ⟨⟨zero_lt_one, by linarith [x.2.2]⟩, ⟨by linarith [x.2.1], by linarith⟩⟩
      have hmeas_int : MeasurableSet (Set.Icc (0 : ℝ) 1 ∩ Metric.ball (x : ℝ) δ) :=
        measurableSet_Icc.inter measurableSet_ball
      rw [unitInterval.measurePreserving_coe.measure_preimage hmeas_int.nullMeasurableSet,
        Measure.restrict_apply hmeas_int]
      have hinter_eq : Set.Icc (0 : ℝ) 1 ∩ Metric.ball (x : ℝ) δ ∩ Set.Icc (0 : ℝ) 1 =
          Set.Icc (0 : ℝ) 1 ∩ Metric.ball (x : ℝ) δ := by
        ext r; simp only [Set.mem_inter_iff]; tauto
      change 0 < (volume : Measure ℝ)
        (Set.Icc (0 : ℝ) 1 ∩ Metric.ball (x : ℝ) δ ∩ Set.Icc (0 : ℝ) 1)
      rw [hinter_eq]
      have h1 : (volume : Measure ℝ) (Set.Ioc (max 0 ((x : ℝ) - δ / 2)) (min 1 ((x : ℝ) + δ / 2))) ≤
          (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1 ∩ Metric.ball (x : ℝ) δ) :=
        measure_mono hsub_int
      rw [Real.volume_Ioc] at h1
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 (sub_pos.2 hlt_end)) h1
    exact lt_of_lt_of_le hlen (measure_mono hV_sub)
  have hv_eq : (renyiMeasure N) V = ∫⁻ x in V, ENNReal.ofReal (renyiDensity N (x : ℝ)) := by
    rw [renyiMeasure_def, withDensity_apply _ hV.measurableSet]
  rw [hv_eq]
  have hlt : 0 < ∫⁻ x in V, ENNReal.ofReal (renyiDensity N (x : ℝ)) := by
    have hmul : ENNReal.ofReal (renyiDensity N 1) * (volume : Measure I) V ≤
        ∫⁻ x in V, ENNReal.ofReal (renyiDensity N (x : ℝ)) := by
      simpa [setLIntegral_const] using setLIntegral_mono' hV.measurableSet fun z _ ↦ hle_c z
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc_pos).ne' hv_vol.ne') hmul
  exact hlt.ne'

private lemma abs_cond_sub_inv_le_futureError {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (s : I)
    {C : Set I} (hC_fut : MeasurableSet[renyiFutureSigma N n] C) :
    |(renyiCondMeasure N s).real C - (renyiMeasure N).real C| ≤
      renyiFutureError N n * (renyiMeasure N).real C := by
  by_cases hC0 : (renyiMeasure N).real C = 0
  · have hC_meas : MeasurableSet C := renyiFutureSigma_le N n C hC_fut
    have := isOpenPosMeasure_renyiMeasure hN
    have hint0 : (∫ u : I, (renyiCondMeasure N u).real C ∂(renyiMeasure N)) = 0 := by
      rw [integral_renyiCondMeasure_real hN hC_meas, hC0]
    have hae0 : ∀ᵐ u ∂(renyiMeasure N), (renyiCondMeasure N u).real C = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ measureReal_nonneg)
        (integrable_renyiCondMeasure_real hN hC_meas)).1 hint0
    have hcont : Continuous fun u : I ↦ (renyiCondMeasure N u).real C :=
      continuous_renyiCondMeasure_real hN hC_meas
    have hzero_all : ∀ u : I, (renyiCondMeasure N u).real C = 0 := by
      intro u
      have hdense : Dense {v : I | (renyiCondMeasure N v).real C = 0} := by
        rw [dense_iff_inter_open]
        intro U hU hUne
        have hU_pos : 0 < (renyiMeasure N) U := hU.measure_pos (renyiMeasure N) hUne
        have hnot_sub : ¬(U ⊆ {v : I | (renyiCondMeasure N v).real C ≠ 0}) := by
          intro hsub
          have h0 : (renyiMeasure N) {v : I | (renyiCondMeasure N v).real C ≠ 0} = 0 :=
            ae_iff.1 hae0
          exact hU_pos.ne' (le_antisymm ((measure_mono hsub).trans_eq h0) (by positivity))
        rw [Set.not_subset] at hnot_sub
        obtain ⟨v, hvU, hv0⟩ := hnot_sub
        simp only [Set.mem_ofPred_eq, not_not] at hv0
        exact ⟨v, hvU, hv0⟩
      exact congr_fun (Continuous.ext_on hdense hcont continuous_const fun _ hv ↦ hv) u
    rw [hzero_all s, hC0]; simp
  · have hC_pos : 0 < (renyiMeasure N).real C := lt_of_le_of_ne measureReal_nonneg (Ne.symm hC0)
    have h1 := abs_cond_div_inv_sub_one_le_futureError hN hn s hC_fut hC_pos
    rwa [div_sub_one hC_pos.ne', abs_div, abs_of_pos hC_pos, div_le_iff₀ hC_pos] at h1

/-- Fundamental cylinder-disintegration bound (eq. `(4.10)` and line 1096):
for all $2 \le N$, $1 \le k$, $1 \le n$, $t \in I$, $A \in \mathcal{B}^k_1$, and
$B \in \mathcal{B}^\infty_{k + n}$,
$$|\rho^t_N(A \cap B) - \rho^t_N(A) \rho_N(B)| \le \varepsilon_{N, n} \rho^t_N(A) \rho_N(B).$$ -/
theorem abs_renyiCondMeasure_real_inter_sub_mul_le {N k n : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k)
    (hn : 1 ≤ n) (t : I) {A B : Set I} (hA : MeasurableSet[renyiPastSigma N k] A)
    (hB : MeasurableSet[renyiFutureSigma N (k + n)] B) :
    |(renyiCondMeasure N t).real (A ∩ B) -
        (renyiCondMeasure N t).real A * (renyiMeasure N).real B| ≤
      renyiFutureError N n * ((renyiCondMeasure N t).real A * (renyiMeasure N).real B) := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  have := isProbabilityMeasure_renyiMeasure hN
  have hA_meas : MeasurableSet A := renyiPastSigma_le N k A hA
  have hB_meas : MeasurableSet B := renyiFutureSigma_le N (k + n) B hB
  obtain ⟨W, hW_adm, hAW⟩ := (measurableSet_renyiPastSigma_iff (Nat.one_le_of_lt hN) hk A).1 hA
  have hB_comap := hB
  rw [renyiFutureSigma_eq_comap hN (by omega)] at hB_comap
  rcases hB_comap with ⟨E, hE, rfl⟩
  have hB_eq : ((renyiMap N)^[k + n - 1]) ⁻¹' E =
      ((renyiMap N)^[k]) ⁻¹' (((renyiMap N)^[n - 1]) ⁻¹' E) := by
    ext x
    simp only [Set.mem_preimage]
    have hidx : k + n - 1 = (n - 1) + k := by omega
    rw [hidx, Function.iterate_add_apply]
  let C : Set I := ((renyiMap N)^[n - 1]) ⁻¹' E
  have hC_fut : MeasurableSet[renyiFutureSigma N n] C := by
    rw [renyiFutureSigma_eq_comap hN hn]
    exact ⟨E, hE, rfl⟩
  have hC_meas : MeasurableSet C := renyiFutureSigma_le N n C hC_fut
  have hB_inv_eq : (renyiMeasure N).real (((renyiMap N)^[k + n - 1]) ⁻¹' E) =
      (renyiMeasure N).real C := by
    rw [hB_eq]
    have hmp : MeasurePreserving ((renyiMap N)^[k]) (renyiMeasure N) (renyiMeasure N) :=
      (measurePreserving_renyiMap hN).iterate k
    simp only [measureReal_def]
    rw [hmp.measure_preimage hC_meas.nullMeasurableSet]
  let idx := Subtype (fun w : Fin k → ℕ ↦ w ∈ W)
  have h_ae_A : A =ᵐ[renyiCondMeasure N t] ⋃ u : idx, renyiCylinder N u.1 := by
    rw [eventuallyEqSet_iff]
    have h1 : ∀ᵐ x ∂(renyiCondMeasure N t), x ≠ (1 : I) := by
      rw [ae_iff]; push Not; simp [measure_singleton]
    filter_upwards [h1] with x hx1
    have hmem : x ∈ A ↔ x ∈ A \ {(1 : I)} := by simp [hx1]
    rw [hmem, hAW]
    simp only [idx, Set.mem_iUnion, exists_prop, SetCoe.exists]
  have h_ae_AB : A ∩ (((renyiMap N)^[k + n - 1]) ⁻¹' E) =ᵐ[renyiCondMeasure N t]
      ⋃ u : idx, (renyiCylinder N u.1 ∩ ((renyiMap N)^[k]) ⁻¹' C) := by
    rw [hB_eq, eventuallyEqSet_iff]
    rw [eventuallyEqSet_iff] at h_ae_A
    filter_upwards [h_ae_A] with x hx
    change (x ∈ A ∧ x ∈ ((renyiMap N)^[k]) ⁻¹' C) ↔
      x ∈ ⋃ u : idx, (renyiCylinder N u.1 ∩ ((renyiMap N)^[k]) ⁻¹' C)
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    rw [hx, Set.mem_iUnion]
    exact ⟨fun ⟨⟨u, hu⟩, hxC⟩ ↦ ⟨u, hu, hxC⟩, fun ⟨u, hu, hxC⟩ ↦ ⟨⟨u, hu⟩, hxC⟩⟩
  have h_sum_A : HasSum (fun u : idx ↦ (renyiCondMeasure N t).real (renyiCylinder N u.1))
      ((renyiCondMeasure N t).real A) := by
    rw [measureReal_congr h_ae_A]
    exact hasSum_measureReal_iUnion (fun _ ↦ measurableSet_renyiCylinder N _)
      (fun u₁ u₂ hne ↦ disjoint_renyiCylinder N (Subtype.coe_ne_coe.2 hne))
  have h_sum_AB : HasSum
      (fun u : idx ↦ (renyiCondMeasure N t).real (renyiCylinder N u.1 ∩ ((renyiMap N)^[k]) ⁻¹' C))
      ((renyiCondMeasure N t).real (A ∩ (((renyiMap N)^[k + n - 1]) ⁻¹' E))) := by
    rw [measureReal_congr h_ae_AB]
    exact hasSum_measureReal_iUnion
      (fun u ↦ (measurableSet_renyiCylinder N _).inter
        (((measurable_renyiMap N).iterate k) hC_meas))
      (fun u₁ u₂ hne ↦ (disjoint_renyiCylinder N (Subtype.coe_ne_coe.2 hne)).mono
        Set.inter_subset_left Set.inter_subset_left)
  have h_sum_prod : HasSum
      (fun u : idx ↦ (renyiCondMeasure N t).real (renyiCylinder N u.1) * (renyiMeasure N).real C)
      ((renyiCondMeasure N t).real A * (renyiMeasure N).real C) :=
    h_sum_A.mul_right _
  have h_sum_diff : HasSum
      (fun u : idx ↦
        (renyiCondMeasure N t).real (renyiCylinder N u.1 ∩ ((renyiMap N)^[k]) ⁻¹' C) -
          (renyiCondMeasure N t).real (renyiCylinder N u.1) * (renyiMeasure N).real C)
      ((renyiCondMeasure N t).real (A ∩ (((renyiMap N)^[k + n - 1]) ⁻¹' E)) -
        (renyiCondMeasure N t).real A * (renyiMeasure N).real C) :=
    h_sum_AB.sub h_sum_prod
  have h_sum_bound : HasSum
      (fun u : idx ↦ renyiFutureError N n *
        ((renyiCondMeasure N t).real (renyiCylinder N u.1) * (renyiMeasure N).real C))
      (renyiFutureError N n * ((renyiCondMeasure N t).real A * (renyiMeasure N).real C)) :=
    h_sum_prod.mul_left _
  have h_term_le : ∀ u : idx,
      ‖(renyiCondMeasure N t).real (renyiCylinder N u.1 ∩ ((renyiMap N)^[k]) ⁻¹' C) -
          (renyiCondMeasure N t).real (renyiCylinder N u.1) * (renyiMeasure N).real C‖ ≤
        renyiFutureError N n *
          ((renyiCondMeasure N t).real (renyiCylinder N u.1) * (renyiMeasure N).real C) := by
    intro u
    rw [Real.norm_eq_abs,
      renyiCondMeasure_real_cylinder_inter_preimage hN t (hW_adm u.1 u.2) hC_meas]
    have hcyl_pos : 0 < (renyiCondMeasure N t).real (renyiCylinder N u.1) :=
      renyiCondMeasure_real_renyiCylinder_pos hN t (hW_adm u.1 u.2)
    have hstep := abs_cond_sub_inv_le_futureError hN hn (renyiWordState N t u.1) hC_fut
    calc
      |(renyiCondMeasure N t).real (renyiCylinder N u.1) *
          (renyiCondMeasure N (renyiWordState N t u.1)).real C -
        (renyiCondMeasure N t).real (renyiCylinder N u.1) * (renyiMeasure N).real C|
        = (renyiCondMeasure N t).real (renyiCylinder N u.1) *
            |(renyiCondMeasure N (renyiWordState N t u.1)).real C - (renyiMeasure N).real C| := by
          rw [← mul_sub, abs_mul, abs_of_pos hcyl_pos]
      _ ≤ (renyiCondMeasure N t).real (renyiCylinder N u.1) *
            (renyiFutureError N n * (renyiMeasure N).real C) :=
          mul_le_mul_of_nonneg_left hstep hcyl_pos.le
      _ = renyiFutureError N n *
            ((renyiCondMeasure N t).real (renyiCylinder N u.1) * (renyiMeasure N).real C) := by
          ring
  rw [hB_inv_eq, ← h_sum_diff.tsum_eq, ← h_sum_bound.tsum_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm h_sum_diff.summable.norm).trans
    (h_sum_diff.summable.norm.tsum_le_tsum h_term_le h_sum_bound.summable)

/-- Two-term bound (line 1070): for all $2 \le N$, $1 \le k$, $1 \le n$, $t \in I$,
$A \in \mathcal{B}^k_1$, and $B \in \mathcal{B}^\infty_{k + n}$,
$$|\rho^t_N(A \cap B) - \rho^t_N(A) \rho^t_N(B)| \le
(\varepsilon_{N, n} + \varepsilon_{N, n + 1}) \rho^t_N(A) \rho_N(B).$$ -/
theorem abs_renyiCondMeasure_real_inter_sub_mul_cond_le {N k n : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k)
    (hn : 1 ≤ n) (t : I) {A B : Set I} (hA : MeasurableSet[renyiPastSigma N k] A)
    (hB : MeasurableSet[renyiFutureSigma N (k + n)] B) :
    |(renyiCondMeasure N t).real (A ∩ B) -
        (renyiCondMeasure N t).real A * (renyiCondMeasure N t).real B| ≤
      (renyiFutureError N n + renyiFutureError N (n + 1)) *
        ((renyiCondMeasure N t).real A * (renyiMeasure N).real B) := by
  have h1 := abs_renyiCondMeasure_real_inter_sub_mul_le hN hk hn t hA hB
  have hB_fut1 : MeasurableSet[renyiFutureSigma N (n + 1)] B :=
    renyiFutureSigma_anti N (by omega) B hB
  have h2 := abs_cond_sub_inv_le_futureError hN (by omega) t hB_fut1
  have hA_nn : 0 ≤ (renyiCondMeasure N t).real A := measureReal_nonneg
  calc
    |(renyiCondMeasure N t).real (A ∩ B) -
        (renyiCondMeasure N t).real A * (renyiCondMeasure N t).real B|
      ≤ |(renyiCondMeasure N t).real (A ∩ B) -
          (renyiCondMeasure N t).real A * (renyiMeasure N).real B| +
        |(renyiCondMeasure N t).real A * (renyiMeasure N).real B -
          (renyiCondMeasure N t).real A * (renyiCondMeasure N t).real B| := abs_sub_le _ _ _
    _ = |(renyiCondMeasure N t).real (A ∩ B) -
          (renyiCondMeasure N t).real A * (renyiMeasure N).real B| +
        (renyiCondMeasure N t).real A *
          |(renyiCondMeasure N t).real B - (renyiMeasure N).real B| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hA_nn, abs_sub_comm ((renyiMeasure N).real B)]
    _ ≤ renyiFutureError N n * ((renyiCondMeasure N t).real A * (renyiMeasure N).real B) +
        (renyiCondMeasure N t).real A *
          (renyiFutureError N (n + 1) * (renyiMeasure N).real B) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 hA_nn)
    _ = (renyiFutureError N n + renyiFutureError N (n + 1)) *
          ((renyiCondMeasure N t).real A * (renyiMeasure N).real B) := by ring

private lemma upperBound_renyiPsiMixing_cond {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (t : I) :
    ∀ r ∈ { r : ℝ | ∃ (k : ℕ) (A B : Set I), 1 ≤ k ∧
      MeasurableSet[renyiPastSigma N k] A ∧
      MeasurableSet[renyiFutureSigma N (k + n)] B ∧
      0 < (renyiCondMeasure N t).real A ∧ 0 < (renyiCondMeasure N t).real B ∧
      r = |(renyiCondMeasure N t).real (A ∩ B) /
        ((renyiCondMeasure N t).real A * (renyiCondMeasure N t).real B) - 1| },
      r ≤ (renyiFutureError N n + renyiFutureError N (n + 1)) /
        (1 - renyiFutureError N (n + 1)) := by
  have hden_pos : 0 < 1 - renyiFutureError N (n + 1) :=
    sub_pos.2 (renyiFutureError_succ_lt_one hN hn)
  rintro r ⟨k, A, B, hk, hA, hB, hA_pos, hB_pos, rfl⟩
  have hB_fut1 : MeasurableSet[renyiFutureSigma N (n + 1)] B :=
    renyiFutureSigma_anti N (by omega) B hB
  have hB_inv_pos : 0 < (renyiMeasure N).real B := by
    by_contra hle; push Not at hle
    have hB0 : (renyiMeasure N).real B = 0 := le_antisymm hle measureReal_nonneg
    have h0 := abs_cond_sub_inv_le_futureError hN (by omega) t hB_fut1
    rw [hB0, sub_zero, mul_zero, abs_nonpos_iff] at h0
    exact hB_pos.ne' h0
  have hstep1 := abs_renyiCondMeasure_real_inter_sub_mul_cond_le hN hk hn t hA hB
  have hstep2 : (1 - renyiFutureError N (n + 1)) * (renyiMeasure N).real B ≤
      (renyiCondMeasure N t).real B := by
    have h2 := abs_cond_div_inv_sub_one_le_futureError hN (by omega) t hB_fut1 hB_inv_pos
    rw [div_sub_one hB_inv_pos.ne', abs_div, abs_of_pos hB_inv_pos, div_le_iff₀ hB_inv_pos,
      abs_le] at h2
    linarith
  have hprod_pos : 0 < (renyiCondMeasure N t).real A * (renyiCondMeasure N t).real B :=
    mul_pos hA_pos hB_pos
  rw [div_sub_one hprod_pos.ne', abs_div, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos]
  calc
    |(renyiCondMeasure N t).real (A ∩ B) -
        (renyiCondMeasure N t).real A * (renyiCondMeasure N t).real B|
      ≤ (renyiFutureError N n + renyiFutureError N (n + 1)) *
          ((renyiCondMeasure N t).real A * (renyiMeasure N).real B) := hstep1
    _ = ((renyiFutureError N n + renyiFutureError N (n + 1)) /
          (1 - renyiFutureError N (n + 1))) *
          ((renyiCondMeasure N t).real A *
            ((1 - renyiFutureError N (n + 1)) * (renyiMeasure N).real B)) := by
        field_simp [hden_pos.ne']
    _ ≤ ((renyiFutureError N n + renyiFutureError N (n + 1)) /
          (1 - renyiFutureError N (n + 1))) *
          ((renyiCondMeasure N t).real A * (renyiCondMeasure N t).real B) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep2 hA_pos.le) ?_
        exact div_nonneg (add_nonneg (renyiFutureError_nonneg hN hn)
          (renyiFutureError_nonneg hN (by omega))) hden_pos.le

/-- Boundedness above of the supremum defining $\psi_{\rho^t_N}(n)$ for $2 \le N$, $1 \le n$,
and $t \in I$. -/
theorem bddAbove_renyiPsiMixing_cond {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (t : I) :
    BddAbove { r : ℝ | ∃ (k : ℕ) (A B : Set I), 1 ≤ k ∧
      MeasurableSet[renyiPastSigma N k] A ∧
      MeasurableSet[renyiFutureSigma N (k + n)] B ∧
      0 < (renyiCondMeasure N t).real A ∧ 0 < (renyiCondMeasure N t).real B ∧
      r = |(renyiCondMeasure N t).real (A ∩ B) /
        ((renyiCondMeasure N t).real A * (renyiCondMeasure N t).real B) - 1| } :=
  ⟨_, upperBound_renyiPsiMixing_cond hN hn t⟩

/-- `Theorem \ref{th.4.2}`, eq. `(4.7)` (lines 1028–1030): for every $2 \le N$, $1 \le n$, and
$t \in I$,
$$\psi_{\rho^t_N}(n) \le \frac{\varepsilon_{N, n} + \varepsilon_{N, n + 1}}
{1 - \varepsilon_{N, n + 1}}.$$ -/
theorem renyiPsiMixing_renyiCondMeasure_le {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (t : I) :
    renyiPsiMixing N (renyiCondMeasure N t) n ≤
      (renyiFutureError N n + renyiFutureError N (n + 1)) /
        (1 - renyiFutureError N (n + 1)) := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  rw [renyiPsiMixing_def]
  exact csSup_le ⟨|(renyiCondMeasure N t).real (Set.univ ∩ Set.univ) /
      ((renyiCondMeasure N t).real Set.univ * (renyiCondMeasure N t).real Set.univ) - 1|,
      1, Set.univ, Set.univ, le_rfl, MeasurableSet.univ, MeasurableSet.univ,
      by simp [probReal_univ], by simp [probReal_univ], rfl⟩
    (upperBound_renyiPsiMixing_cond hN hn t)

private lemma upperBound_renyiPsiMixing_inv {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    ∀ r ∈ { r : ℝ | ∃ (k : ℕ) (A B : Set I), 1 ≤ k ∧
      MeasurableSet[renyiPastSigma N k] A ∧
      MeasurableSet[renyiFutureSigma N (k + n)] B ∧
      0 < (renyiMeasure N).real A ∧ 0 < (renyiMeasure N).real B ∧
      r = |(renyiMeasure N).real (A ∩ B) /
        ((renyiMeasure N).real A * (renyiMeasure N).real B) - 1| },
      r ≤ renyiFutureError N n := by
  have := isProbabilityMeasure_renyiMeasure hN
  rintro r ⟨k, A, B, hk, hA, hB, hA_pos, hB_pos, rfl⟩
  have hA_meas : MeasurableSet A := renyiPastSigma_le N k A hA
  have hB_meas : MeasurableSet B := renyiFutureSigma_le N (k + n) B hB
  have hprod_pos : 0 < (renyiMeasure N).real A * (renyiMeasure N).real B := mul_pos hA_pos hB_pos
  rw [div_sub_one hprod_pos.ne', abs_div, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos]
  have hint_AB : (renyiMeasure N).real (A ∩ B) =
      ∫ t : I, (renyiCondMeasure N t).real (A ∩ B) ∂(renyiMeasure N) :=
    (integral_renyiCondMeasure_real hN (hA_meas.inter hB_meas)).symm
  have hint_A : (renyiMeasure N).real A * (renyiMeasure N).real B =
      ∫ t : I, (renyiCondMeasure N t).real A * (renyiMeasure N).real B ∂(renyiMeasure N) := by
    rw [integral_mul_const, integral_renyiCondMeasure_real hN hA_meas]
  have hint_rhs : renyiFutureError N n * ((renyiMeasure N).real A * (renyiMeasure N).real B) =
      ∫ t : I, renyiFutureError N n *
        ((renyiCondMeasure N t).real A * (renyiMeasure N).real B) ∂(renyiMeasure N) := by
    rw [integral_const_mul, hint_A]
  rw [hint_rhs, hint_AB, hint_A,
    ← integral_sub (integrable_renyiCondMeasure_real hN (hA_meas.inter hB_meas))
      ((integrable_renyiCondMeasure_real hN hA_meas).mul_const _), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa [Real.norm_eq_abs] using integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (((integrable_renyiCondMeasure_real hN hA_meas).mul_const _).const_mul _)
    (Eventually.of_forall fun t ↦ abs_renyiCondMeasure_real_inter_sub_mul_le hN hk hn t hA hB)

/-- Boundedness above of the supremum defining $\psi_{\rho_N}(n)$ for $2 \le N$ and
$1 \le n$. -/
theorem bddAbove_renyiPsiMixing_inv {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    BddAbove { r : ℝ | ∃ (k : ℕ) (A B : Set I), 1 ≤ k ∧
      MeasurableSet[renyiPastSigma N k] A ∧
      MeasurableSet[renyiFutureSigma N (k + n)] B ∧
      0 < (renyiMeasure N).real A ∧ 0 < (renyiMeasure N).real B ∧
      r = |(renyiMeasure N).real (A ∩ B) /
        ((renyiMeasure N).real A * (renyiMeasure N).real B) - 1| } :=
  ⟨_, upperBound_renyiPsiMixing_inv hN hn⟩

private lemma reverseWord_involutive {k : ℕ} (w : Fin k → ℕ) :
    (fun j : Fin k ↦ (fun i : Fin k ↦ w ⟨k - 1 - i.1, by omega⟩) ⟨k - 1 - j.1, by omega⟩) = w := by
  ext j
  refine congr_arg w (Fin.ext ?_)
  dsimp
  omega

private lemma list_ofFn_reverse_eq {k : ℕ} (w : Fin k → ℕ) :
    (List.ofFn w).reverse = List.ofFn (fun j : Fin k ↦ w ⟨k - 1 - j.1, by omega⟩) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.reverse_cons, ih (fun i : Fin k ↦ w i.succ)]
    rw [List.ofFn_succ', List.concat_eq_append]
    refine congr_arg₂ (· ++ ·) (congr_arg List.ofFn (funext fun i ↦ ?_)) (by simp)
    refine congr_arg w (Fin.ext ?_)
    dsimp; omega

private lemma renyiMeasure_real_renyiCylinder_pos {N k : ℕ} (hN : 2 ≤ N)
    {w : Fin k → ℕ} (hw : ∀ j, N ≤ w j) :
    0 < (renyiMeasure N).real (renyiCylinder N w) := by
  have := isProbabilityMeasure_renyiMeasure hN
  have := isOpenPosMeasure_renyiMeasure hN
  rw [← integral_renyiCondMeasure_real hN (measurableSet_renyiCylinder N w)]
  have hcont : Continuous fun t : I ↦ (renyiCondMeasure N t).real (renyiCylinder N w) :=
    continuous_renyiCondMeasure_real hN (measurableSet_renyiCylinder N w)
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ measureReal_nonneg)
    (integrable_renyiCondMeasure_real hN (measurableSet_renyiCylinder N w))]
  have hsupp_open : IsOpen (Function.support fun t : I ↦
      (renyiCondMeasure N t).real (renyiCylinder N w)) :=
    isOpen_ne_fun hcont continuous_const
  exact hsupp_open.measure_pos (renyiMeasure N)
    ⟨0, (renyiCondMeasure_real_renyiCylinder_pos hN 0 hw).ne'⟩

private lemma renyiMeasure_cylinder_inter_preimage_eq_integral {N k : ℕ} (hN : 2 ≤ N)
    {w : Fin k → ℕ} (hw : ∀ j, N ≤ w j) {A : Set I} (hA : MeasurableSet A) :
    (renyiMeasure N).real (renyiCylinder N w ∩ (renyiMap N)^[k] ⁻¹' A) =
      ∫ u in renyiCylinder N (fun j : Fin k ↦ w ⟨k - 1 - j.1, by omega⟩),
        (renyiCondMeasure N u).real A ∂(renyiMeasure N) := by
  let wRev : Fin k → ℕ := fun j ↦ w ⟨k - 1 - j.1, by omega⟩
  have hwRev : ∀ j, N ≤ wRev j := fun j ↦ hw _
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  rw [← renyiExtMeasure_real_prod_eq_integral_snd hN hA (measurableSet_renyiCylinder N wRev)]
  have hmp : MeasurePreserving ((renyiNatExt N)^[k]) (renyiExtMeasure N) (renyiExtMeasure N) :=
    (measurePreserving_renyiNatExt hN).iterate k
  have hmeas_S : MeasurableSet (A ×ˢ renyiCylinder N wRev) :=
    hA.prod (measurableSet_renyiCylinder N wRev)
  have hpre : (renyiExtMeasure N).real (A ×ˢ renyiCylinder N wRev) =
      (renyiExtMeasure N).real ((renyiNatExt N)^[k] ⁻¹' (A ×ˢ renyiCylinder N wRev)) := by
    simp only [measureReal_def]
    rw [hmp.measure_preimage hmeas_S.nullMeasurableSet]
  rw [hpre]
  have hae : (renyiNatExt N)^[k] ⁻¹' (A ×ˢ renyiCylinder N wRev) =ᵐ[renyiExtMeasure N]
      (renyiCylinder N w ∩ (renyiMap N)^[k] ⁻¹' A) ×ˢ Set.univ := by
    rw [eventuallyEqSet_iff]
    filter_upwards [ae_fst_ne_one_and_snd_ne_one_renyiExtMeasure N] with p ⟨hp1, hp2⟩
    have hit := iterate_renyiNatExt_of_ne_one N k hp1
    let wx : Fin k → ℕ := fun j ↦ renyiNatDigit N (j.1 + 1) p.1
    have hwx_adm : ∀ j, N ≤ wx j := fun j ↦ le_renyiNatDigit hN1 (Or.inl hp1)
    let wxRev : Fin k → ℕ := fun j ↦ wx ⟨k - 1 - j.1, by omega⟩
    have hwxRev_adm : ∀ j, N ≤ wxRev j := fun j ↦ hwx_adm _
    have hsnd_eq : ((renyiNatExt N)^[k] p).2 = renyiFiniteEval N (List.ofFn wxRev) p.2 := by
      rw [hit, renyiWordState_eq_renyiFiniteEval_reverse, list_ofFn_reverse_eq]
    have hsnd_mem : ((renyiNatExt N)^[k] p).2 ∈ renyiCylinder N wxRev := by
      rw [hsnd_eq]
      rcases k.eq_zero_or_pos with rfl | hk
      · simp
      · rw [renyiCylinder_eq_Ico hN1 hk hwxRev_adm, Set.mem_Ico]
        refine ⟨(strictMono_renyiFiniteEval hN1 ?_).monotone (zero_le_I p.2),
          strictMono_renyiFiniteEval hN1 ?_ (Subtype.coe_lt_coe.1 (coe_lt_one_of_ne_one hp2))⟩
        · rintro m hm; rcases List.mem_ofFn.1 hm with ⟨j, rfl⟩; exact hwxRev_adm j
        · rintro m hm; rcases List.mem_ofFn.1 hm with ⟨j, rfl⟩; exact hwxRev_adm j
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Set.mem_univ, and_true]
    constructor
    · rintro ⟨hfstA, hsndRev⟩
      have heq_wRev : wxRev = wRev := by
        by_contra hne
        exact Set.disjoint_left.1 (disjoint_renyiCylinder N hne) hsnd_mem hsndRev
      have heq_w : wx = w := by
        have h1 := congr_arg (fun v : Fin k → ℕ ↦ fun j : Fin k ↦ v ⟨k - 1 - j.1, by omega⟩)
          heq_wRev
        simpa [wxRev, wRev, reverseWord_involutive] using h1
      rw [fst_iterate_renyiNatExt] at hfstA
      refine ⟨?_, hfstA⟩
      rw [renyiCylinder_def, Set.mem_ofPred_eq]
      intro j
      rw [renyiDigit_eq_coe_renyiNatDigit N (Or.inl hp1)]
      exact congr_arg Nat.cast (congr_fun heq_w j)
    · rintro ⟨hxw, hfstA⟩
      have heq_w : wx = w := by
        rw [renyiCylinder_def, Set.mem_ofPred_eq] at hxw
        ext j
        have hj := hxw j
        rw [renyiDigit_eq_coe_renyiNatDigit N (Or.inl hp1)] at hj
        exact ENat.natCast_inj.1 hj
      have heq_wRev : wxRev = wRev := by
        ext j; exact congr_fun heq_w _
      refine ⟨?_, heq_wRev ▸ hsnd_mem⟩
      rw [hit]; exact hfstA
  rw [measureReal_congr hae, renyiExtMeasure_real_prod_univ hN
    ((measurableSet_renyiCylinder N w).inter (((measurable_renyiMap N).iterate k) hA))]

/-- `Theorem \ref{th.4.2}`, eq. `(4.8)` (lines 1034–1036): for every $2 \le N$ and $1 \le n$,
$$\psi_{\rho_N}(n) = \varepsilon_{N, n}.$$ -/
theorem renyiPsiMixing_renyiMeasure_eq {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    renyiPsiMixing N (renyiMeasure N) n = renyiFutureError N n := by
  have := isProbabilityMeasure_renyiMeasure hN
  refine le_antisymm ?_ ?_
  · rw [renyiPsiMixing_def]
    exact csSup_le ⟨|(renyiMeasure N).real (Set.univ ∩ Set.univ) /
        ((renyiMeasure N).real Set.univ * (renyiMeasure N).real Set.univ) - 1|,
        1, Set.univ, Set.univ, le_rfl, MeasurableSet.univ, MeasurableSet.univ,
        by simp [probReal_univ], by simp [probReal_univ], rfl⟩
      (upperBound_renyiPsiMixing_inv hN hn)
  · rw [renyiFutureError_def]
    refine csSup_le ⟨|(renyiCondMeasure N 0).real Set.univ / (renyiMeasure N).real Set.univ - 1|,
        0, Set.univ, MeasurableSet.univ, by simp [probReal_univ], rfl⟩ ?_
    rintro r ⟨t, A, hA_fut, hA_pos, rfl⟩
    have hA_meas : MeasurableSet A := renyiFutureSigma_le N n A hA_fut
    have hcont : Continuous fun u : I ↦ (renyiCondMeasure N u).real A :=
      continuous_renyiCondMeasure_real hN hA_meas
    have h_ne_one : ∀ s : I, s ≠ 1 →
        |(renyiCondMeasure N s).real A / (renyiMeasure N).real A - 1| ≤
          renyiPsiMixing N (renyiMeasure N) n := by
      intro s hs1
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.1 hcont s (η * (renyiMeasure N).real A)
        (mul_pos hη hA_pos)
      have hN_inv_lt : (1 / (N : ℝ)) < 1 := by
        have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
        rw [div_lt_one (by linarith)]; linarith
      obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hδ_pos hN_inv_lt
      let k : ℕ := k₀ + 1
      have hk1 : 1 ≤ k := by omega
      have hpow_lt : (1 / (N : ℝ)) ^ k < δ :=
        (pow_le_pow_of_le_one (by positivity) hN_inv_lt.le (Nat.le_add_right k₀ 1)).trans_lt hk₀
      have hs_mem : s ∈ Set.univ \ {(1 : I)} := by simp [hs1]
      rw [← biUnion_renyiCylinder_admissible_eq_compl_singleton_one (Nat.one_le_of_lt hN) hk1,
        Set.mem_iUnion] at hs_mem
      obtain ⟨v, hv_mem⟩ := hs_mem
      rw [Set.mem_iUnion] at hv_mem
      obtain ⟨hv_adm, hsv⟩ := hv_mem
      let w : Fin k → ℕ := fun j ↦ v ⟨k - 1 - j.1, by omega⟩
      have hw_adm : ∀ j, N ≤ w j := fun j ↦ hv_adm _
      have hw_rev : (fun j : Fin k ↦ w ⟨k - 1 - j.1, by omega⟩) = v := reverseWord_involutive v
      have hint_w := renyiMeasure_cylinder_inter_preimage_eq_integral hN hw_adm hA_meas
      rw [hw_rev] at hint_w
      have hint_w_univ :=
        renyiMeasure_cylinder_inter_preimage_eq_integral hN hw_adm MeasurableSet.univ
      rw [hw_rev, Set.preimage_univ, Set.inter_univ] at hint_w_univ
      have hw_pos : 0 < (renyiMeasure N).real (renyiCylinder N w) :=
        renyiMeasure_real_renyiCylinder_pos hN hw_adm
      have hv_pos : 0 < (renyiMeasure N).real (renyiCylinder N v) := by
        rw [hint_w_univ] at hw_pos
        have huniv1 : ∀ u : I, (renyiCondMeasure N u).real Set.univ = 1 := fun u ↦ by
          have := isProbabilityMeasure_renyiCondMeasure hN u; simp [probReal_univ]
        simpa [huniv1, measureReal_def] using hw_pos
      have hw_eq_v : (renyiMeasure N).real (renyiCylinder N w) =
          (renyiMeasure N).real (renyiCylinder N v) := by
        rw [hint_w_univ]
        have huniv1 : ∀ u : I, (renyiCondMeasure N u).real Set.univ = 1 := fun u ↦ by
          have := isProbabilityMeasure_renyiCondMeasure hN u; simp [probReal_univ]
        simp [huniv1, measureReal_def]
      have hBk_fut : MeasurableSet[renyiFutureSigma N (k + n)] (((renyiMap N)^[k]) ⁻¹' A) := by
        rw [renyiFutureSigma_eq_comap hN hn] at hA_fut
        rcases hA_fut with ⟨E, hE, rfl⟩
        rw [renyiFutureSigma_eq_comap hN (by omega)]
        refine ⟨E, hE, ?_⟩
        ext x; simp only [Set.mem_preimage]
        have hidx : k + n - 1 = (n - 1) + k := by omega
        rw [hidx, Function.iterate_add_apply]
      have hBk_pos : 0 < (renyiMeasure N).real (((renyiMap N)^[k]) ⁻¹' A) := by
        have hmp : MeasurePreserving ((renyiMap N)^[k]) (renyiMeasure N) (renyiMeasure N) :=
          (measurePreserving_renyiMap hN).iterate k
        simpa [measureReal_def, hmp.measure_preimage hA_meas.nullMeasurableSet] using hA_pos
      have hpsi_le : |(renyiMeasure N).real (renyiCylinder N w ∩ ((renyiMap N)^[k]) ⁻¹' A) /
          ((renyiMeasure N).real (renyiCylinder N w) *
            (renyiMeasure N).real (((renyiMap N)^[k]) ⁻¹' A)) - 1| ≤
          renyiPsiMixing N (renyiMeasure N) n := by
        rw [renyiPsiMixing_def]
        exact le_csSup (bddAbove_renyiPsiMixing_inv hN hn)
          ⟨k, renyiCylinder N w, ((renyiMap N)^[k]) ⁻¹' A, hk1,
            measurableSet_renyiPastSigma_renyiCylinder N w, hBk_fut, hw_pos, hBk_pos, rfl⟩
      have hclose : ∀ u ∈ renyiCylinder N v,
          |(renyiCondMeasure N u).real A - (renyiCondMeasure N s).real A| ≤
            η * (renyiMeasure N).real A := by
        intro u huv
        have hdist : dist u s < δ := by
          rw [Subtype.dist_eq, Real.dist_eq]
          rw [renyiCylinder_eq_Ico (Nat.one_le_of_lt hN) hk1 hv_adm] at huv hsv
          have hlen : |(renyiFiniteEval N (List.ofFn v) 1 : ℝ) -
              (renyiFiniteEval N (List.ofFn v) 0 : ℝ)| ≤ (1 / (N : ℝ)) ^ k := by
            have h1 := abs_coe_renyiFiniteEval_sub_le hN (w := List.ofFn v) (fun m hm ↦ by
              rcases List.mem_ofFn.1 hm with ⟨j, rfl⟩; exact hv_adm j) 1 0
            simpa [List.length_ofFn] using h1
          have h0_le_u : (renyiFiniteEval N (List.ofFn v) 0 : ℝ) ≤ (u : ℝ) :=
            Subtype.coe_le_coe.1 huv.1
          have hu_le_1 : (u : ℝ) ≤ (renyiFiniteEval N (List.ofFn v) 1 : ℝ) :=
            (Subtype.coe_lt_coe.1 huv.2).le
          have h0_le_s : (renyiFiniteEval N (List.ofFn v) 0 : ℝ) ≤ (s : ℝ) :=
            Subtype.coe_le_coe.1 hsv.1
          have hs_le_1 : (s : ℝ) ≤ (renyiFiniteEval N (List.ofFn v) 1 : ℝ) :=
            (Subtype.coe_lt_coe.1 hsv.2).le
          rw [abs_of_nonneg (by linarith)] at hlen
          rw [abs_lt]
          constructor <;> linarith
        exact (@hδ u hdist).le
      have hint_close : |∫ u in renyiCylinder N v,
          ((renyiCondMeasure N u).real A - (renyiCondMeasure N s).real A) ∂(renyiMeasure N)| ≤
          η * (renyiMeasure N).real A * (renyiMeasure N).real (renyiCylinder N v) := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom : IntegrableOn (fun _ : I ↦ η * (renyiMeasure N).real A) (renyiCylinder N v)
            (renyiMeasure N) := (integrable_const _).integrableOn
        refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hdom
          (ae_restrict_of_forall_mem (measurableSet_renyiCylinder N v) hclose)).trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hsub_int : (∫ u in renyiCylinder N v,
          ((renyiCondMeasure N u).real A - (renyiCondMeasure N s).real A) ∂(renyiMeasure N)) =
          (renyiMeasure N).real (renyiCylinder N w ∩ ((renyiMap N)^[k]) ⁻¹' A) -
            (renyiCondMeasure N s).real A * (renyiMeasure N).real (renyiCylinder N v) := by
        rw [integral_sub ((integrable_renyiCondMeasure_real hN hA_meas).integrableOn)
          ((integrable_const _).integrableOn), hint_w, setIntegral_const, smul_eq_mul, mul_comm]
      rw [hsub_int] at hint_close
      have hBk_eq : (renyiMeasure N).real (((renyiMap N)^[k]) ⁻¹' A) = (renyiMeasure N).real A := by
        have hmp : MeasurePreserving ((renyiMap N)^[k]) (renyiMeasure N) (renyiMeasure N) :=
          (measurePreserving_renyiMap hN).iterate k
        simp only [measureReal_def]
        rw [hmp.measure_preimage hA_meas.nullMeasurableSet]
      have hprod_wv : (renyiMeasure N).real (renyiCylinder N w) *
          (renyiMeasure N).real (((renyiMap N)^[k]) ⁻¹' A) =
          (renyiMeasure N).real A * (renyiMeasure N).real (renyiCylinder N v) := by
        rw [hw_eq_v, hBk_eq]; ring
      rw [hprod_wv, div_sub_one (mul_pos hA_pos hv_pos).ne', abs_div,
        abs_of_pos (mul_pos hA_pos hv_pos), div_le_iff₀ (mul_pos hA_pos hv_pos)] at hpsi_le
      have htri : |(renyiCondMeasure N s).real A - (renyiMeasure N).real A| *
          (renyiMeasure N).real (renyiCylinder N v) ≤
          (renyiPsiMixing N (renyiMeasure N) n + η) *
            ((renyiMeasure N).real A * (renyiMeasure N).real (renyiCylinder N v)) := by
        have h1 : |((renyiCondMeasure N s).real A - (renyiMeasure N).real A) *
            (renyiMeasure N).real (renyiCylinder N v)| ≤
            |(renyiMeasure N).real (renyiCylinder N w ∩ ((renyiMap N)^[k]) ⁻¹' A) -
              (renyiCondMeasure N s).real A * (renyiMeasure N).real (renyiCylinder N v)| +
            |(renyiMeasure N).real (renyiCylinder N w ∩ ((renyiMap N)^[k]) ⁻¹' A) -
              (renyiMeasure N).real A * (renyiMeasure N).real (renyiCylinder N v)| := by
          have hid : ((renyiCondMeasure N s).real A - (renyiMeasure N).real A) *
              (renyiMeasure N).real (renyiCylinder N v) =
              ((renyiCondMeasure N s).real A * (renyiMeasure N).real (renyiCylinder N v) -
                (renyiMeasure N).real (renyiCylinder N w ∩ ((renyiMap N)^[k]) ⁻¹' A)) -
              ((renyiMeasure N).real A * (renyiMeasure N).real (renyiCylinder N v) -
                (renyiMeasure N).real (renyiCylinder N w ∩ ((renyiMap N)^[k]) ⁻¹' A)) := by
            ring
          rw [hid]
          simpa [zero_sub, sub_zero, abs_sub_comm] using
            abs_sub_le
              ((renyiCondMeasure N s).real A * (renyiMeasure N).real (renyiCylinder N v) -
                (renyiMeasure N).real (renyiCylinder N w ∩ ((renyiMap N)^[k]) ⁻¹' A))
              0
              ((renyiMeasure N).real A * (renyiMeasure N).real (renyiCylinder N v) -
                (renyiMeasure N).real (renyiCylinder N w ∩ ((renyiMap N)^[k]) ⁻¹' A))
        rw [abs_mul, abs_of_pos hv_pos] at h1
        linarith
      have hdiv_v : |(renyiCondMeasure N s).real A - (renyiMeasure N).real A| ≤
          (renyiPsiMixing N (renyiMeasure N) n + η) * (renyiMeasure N).real A := by
        nlinarith
      rwa [div_sub_one hA_pos.ne', abs_div, abs_of_pos hA_pos, div_le_iff₀ hA_pos]
    by_cases ht1 : t = 1
    · subst ht1
      have hmem_I : ∀ m : ℕ, 1 - 1 / ((m : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by
        have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        exact ⟨sub_nonneg.2 ((div_le_one (by linarith)).2 (by linarith)),
          sub_le_self 1 (by positivity)⟩
      have hseq_ne : ∀ m : ℕ, (⟨1 - 1 / ((m : ℝ) + 2), hmem_I m⟩ : I) ≠ 1 := by
        intro m hm
        have := congr_arg Subtype.val hm
        dsimp at this
        have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hpos : 0 < 1 / ((m : ℝ) + 2) := one_div_pos.2 hm2
        linarith
      have hseq_tendsto : Tendsto (fun m : ℕ ↦ (⟨1 - 1 / ((m : ℝ) + 2), hmem_I m⟩ : I))
          atTop (𝓝 (1 : I)) := by
        rw [tendsto_subtype_rng]
        have hlim : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.sub hlim
      have hlim_val : Tendsto (fun m : ℕ ↦
          |(renyiCondMeasure N ⟨1 - 1 / ((m : ℝ) + 2), hmem_I m⟩).real A /
            (renyiMeasure N).real A - 1|) atTop
          (𝓝 (|(renyiCondMeasure N 1).real A / (renyiMeasure N).real A - 1|)) :=
        (((hcont.continuousAt.tendsto.comp hseq_tendsto).div_const _).sub
          tendsto_const_nhds).abs
      exact le_of_tendsto hlim_val (Eventually.of_forall fun m ↦ h_ne_one _ (hseq_ne m))
    · exact h_ne_one t ht1

private lemma upperBound_renyiExtPsiMixing {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    ∀ r ∈ { r : ℝ | ∃ (k : ℤ) (A B : Set (I × I)),
      MeasurableSet[renyiExtPastSigma N k] A ∧
      MeasurableSet[renyiExtFutureSigma N (k + (n : ℤ))] B ∧
      0 < (renyiExtMeasure N).real A ∧ 0 < (renyiExtMeasure N).real B ∧
      r = |(renyiExtMeasure N).real (A ∩ B) /
        ((renyiExtMeasure N).real A * (renyiExtMeasure N).real B) - 1| },
      r ≤ renyiFutureError N n := by
  have := isProbabilityMeasure_renyiMeasure hN
  have := isProbabilityMeasure_renyiExtMeasure hN
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  rintro r ⟨k, A, B, hA, hB, hA_pos, hB_pos, rfl⟩
  have hmp : MeasurePreserving (renyiNatExtZPow N (-k)) (renyiExtMeasure N) (renyiExtMeasure N) :=
    measurePreserving_renyiNatExtZPow hN (-k)
  let D₀ : I × I → ℕ → ℕ∞ := fun p m ↦ renyiExtDigit N ((0 : ℤ) - (m : ℤ)) p
  let Dk : I × I → ℕ → ℕ∞ := fun p m ↦ renyiExtDigit N (k - (m : ℤ)) p
  have hcomap_past_k : renyiExtPastSigma N k = MeasurableSpace.comap Dk inferInstance := by
    rw [renyiExtPastSigma_def, show (inferInstance : MeasurableSpace (ℕ → ℕ∞)) =
      ⨆ m : ℕ, MeasurableSpace.comap (Function.eval m) inferInstance from rfl,
      MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]; rfl
  rw [hcomap_past_k] at hA
  rcases hA with ⟨SA, hSA, rfl⟩
  have hmeas_D₀ : Measurable[renyiExtPastSigma N 0] D₀ :=
    (@measurable_pi_iff (I × I) ℕ (fun _ ↦ ℕ∞) (renyiExtPastSigma N 0) _ D₀).2 fun m ↦ by
      rw [renyiExtPastSigma_def]
      exact @Measurable.of_comap_le (I × I) ℕ∞
        (⨆ r : ℕ, MeasurableSpace.comap (renyiExtDigit N ((0 : ℤ) - (r : ℤ))) inferInstance) _
        (renyiExtDigit N ((0 : ℤ) - (m : ℤ)))
        (le_iSup (fun r : ℕ ↦
          MeasurableSpace.comap (renyiExtDigit N ((0 : ℤ) - (r : ℤ))) inferInstance) m)
  let A' : Set (I × I) := D₀ ⁻¹' SA
  have hA'_past : MeasurableSet[renyiExtPastSigma N 0] A' := hmeas_D₀ hSA
  have hae_A : renyiNatExtZPow N (-k) ⁻¹' (Dk ⁻¹' SA) =ᵐ[renyiExtMeasure N] A' := by
    rw [eventuallyEqSet_iff]
    filter_upwards [ae_fst_ne_one_and_snd_ne_one_renyiExtMeasure N] with p ⟨hp1, hp2⟩
    have hseq : Dk (renyiNatExtZPow N (-k) p) = D₀ p := funext fun m ↦ by
      dsimp [Dk, D₀]
      rw [← renyiExtDigit_add hN1 (k - (m : ℤ)) (-k) hp1 hp2]
      congr 1; ring
    simp [A', hseq]
  let Fn : I × I → ℕ → ℕ∞ := fun p m ↦ renyiExtDigit N ((n : ℤ) + (m : ℤ)) p
  let Fk : I × I → ℕ → ℕ∞ := fun p m ↦ renyiExtDigit N ((k + (n : ℤ)) + (m : ℤ)) p
  have hcomap_fut_k :
      renyiExtFutureSigma N (k + (n : ℤ)) = MeasurableSpace.comap Fk inferInstance := by
    rw [renyiExtFutureSigma_def, show (inferInstance : MeasurableSpace (ℕ → ℕ∞)) =
      ⨆ m : ℕ, MeasurableSpace.comap (Function.eval m) inferInstance from rfl,
      MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]; rfl
  rw [hcomap_fut_k] at hB
  rcases hB with ⟨SB, hSB, rfl⟩
  have hmeas_Fn : Measurable[renyiExtFutureSigma N (n : ℤ)] Fn :=
    (@measurable_pi_iff (I × I) ℕ (fun _ ↦ ℕ∞) (renyiExtFutureSigma N (n : ℤ)) _ Fn).2 fun m ↦ by
      rw [renyiExtFutureSigma_def]
      exact @Measurable.of_comap_le (I × I) ℕ∞
        (⨆ r : ℕ, MeasurableSpace.comap (renyiExtDigit N ((n : ℤ) + (r : ℤ))) inferInstance) _
        (renyiExtDigit N ((n : ℤ) + (m : ℤ)))
        (le_iSup (fun r : ℕ ↦
          MeasurableSpace.comap (renyiExtDigit N ((n : ℤ) + (r : ℤ))) inferInstance) m)
  let B' : Set (I × I) := Fn ⁻¹' SB
  have hB'_fut : MeasurableSet[renyiExtFutureSigma N (n : ℤ)] B' := hmeas_Fn hSB
  have hae_B : renyiNatExtZPow N (-k) ⁻¹' (Fk ⁻¹' SB) =ᵐ[renyiExtMeasure N] B' := by
    rw [eventuallyEqSet_iff]
    filter_upwards [ae_fst_ne_one_and_snd_ne_one_renyiExtMeasure N] with p ⟨hp1, hp2⟩
    have hseq : Fk (renyiNatExtZPow N (-k) p) = Fn p := funext fun m ↦ by
      dsimp [Fk, Fn]
      rw [← renyiExtDigit_add hN1 ((k + (n : ℤ)) + (m : ℤ)) (-k) hp1 hp2]
      congr 1; ring
    simp [B', hseq]
  obtain ⟨EB, hEB_meas, hae_EB⟩ :=
    exists_ae_eq_univ_prod_of_measurableSet_renyiExtPastSigma_zero hN1 hA'_past
  obtain ⟨EA, hEA_fut, hB'_eq⟩ :=
    (measurableSet_renyiExtFutureSigma_natCast_iff N hn B').1 hB'_fut
  have hEA_meas : MeasurableSet EA := renyiFutureSigma_le N n EA hEA_fut
  have hA_meas_amb : MeasurableSet (Dk ⁻¹' SA) :=
    renyiExtPastSigma_le N k _ (hcomap_past_k ▸ ⟨SA, hSA, rfl⟩)
  have hB_meas_amb : MeasurableSet (Fk ⁻¹' SB) :=
    renyiExtFutureSigma_le N (k + (n : ℤ)) _ (hcomap_fut_k ▸ ⟨SB, hSB, rfl⟩)
  have hae_B_EA : renyiNatExtZPow N (-k) ⁻¹' (Fk ⁻¹' SB) =ᵐ[renyiExtMeasure N] EA ×ˢ Set.univ :=
    hae_B.trans (Eventually.of_forall fun p ↦ by rw [hB'_eq])
  have hA_eq : (renyiExtMeasure N).real (Dk ⁻¹' SA) = (renyiMeasure N).real EB := by
    have h1 : (renyiExtMeasure N).real (Dk ⁻¹' SA) =
        (renyiExtMeasure N).real (renyiNatExtZPow N (-k) ⁻¹' (Dk ⁻¹' SA)) := by
      simp only [measureReal_def]; rw [hmp.measure_preimage hA_meas_amb.nullMeasurableSet]
    rw [h1, measureReal_congr (hae_A.trans hae_EB), renyiExtMeasure_real_univ_prod hN hEB_meas]
  have hB_eq : (renyiExtMeasure N).real (Fk ⁻¹' SB) = (renyiMeasure N).real EA := by
    have h1 : (renyiExtMeasure N).real (Fk ⁻¹' SB) =
        (renyiExtMeasure N).real (renyiNatExtZPow N (-k) ⁻¹' (Fk ⁻¹' SB)) := by
      simp only [measureReal_def]; rw [hmp.measure_preimage hB_meas_amb.nullMeasurableSet]
    rw [h1, measureReal_congr hae_B_EA, renyiExtMeasure_real_prod_univ hN hEA_meas]
  have hAB_eq : (renyiExtMeasure N).real ((Dk ⁻¹' SA) ∩ (Fk ⁻¹' SB)) =
      (renyiExtMeasure N).real (EA ×ˢ EB) := by
    have h1 : (renyiExtMeasure N).real ((Dk ⁻¹' SA) ∩ (Fk ⁻¹' SB)) =
        (renyiExtMeasure N).real (renyiNatExtZPow N (-k) ⁻¹' ((Dk ⁻¹' SA) ∩ (Fk ⁻¹' SB))) := by
      simp only [measureReal_def]
      rw [hmp.measure_preimage (hA_meas_amb.inter hB_meas_amb).nullMeasurableSet]
    have hae_inter :
        renyiNatExtZPow N (-k) ⁻¹' ((Dk ⁻¹' SA) ∩ (Fk ⁻¹' SB)) =ᵐ[renyiExtMeasure N]
          EA ×ˢ EB := by
      have hae_A' := hae_A.trans hae_EB
      rw [eventuallyEqSet_iff] at hae_A' hae_B_EA ⊢
      filter_upwards [hae_A', hae_B_EA] with p hp1 hp2
      change (p ∈ renyiNatExtZPow N (-k) ⁻¹' (Dk ⁻¹' SA) ∧
        p ∈ renyiNatExtZPow N (-k) ⁻¹' (Fk ⁻¹' SB)) ↔ p ∈ EA ×ˢ EB
      rw [hp1, hp2]
      simp [and_comm]
    rw [h1, measureReal_congr hae_inter]
  rw [hA_eq] at hA_pos
  rw [hB_eq] at hB_pos
  rw [hA_eq, hB_eq, hAB_eq, renyiExtMeasure_real_prod_eq_integral_snd hN hEA_meas hEB_meas]
  have hprod_pos : 0 < (renyiMeasure N).real EB * (renyiMeasure N).real EA :=
    mul_pos hA_pos hB_pos
  rw [div_sub_one hprod_pos.ne', abs_div, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos]
  have hint_prod : (renyiMeasure N).real EB * (renyiMeasure N).real EA =
      ∫ _ in EB, (renyiMeasure N).real EA ∂(renyiMeasure N) := by
    rw [setIntegral_const, smul_eq_mul]
  have hint_rhs : renyiFutureError N n * ((renyiMeasure N).real EB * (renyiMeasure N).real EA) =
      ∫ _ in EB, renyiFutureError N n * (renyiMeasure N).real EA ∂(renyiMeasure N) := by
    rw [setIntegral_const, smul_eq_mul]; ring
  rw [hint_rhs, hint_prod,
    ← integral_sub ((integrable_renyiCondMeasure_real hN hEA_meas).integrableOn)
      ((integrable_const _).integrableOn), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    ((integrable_const _).integrableOn) (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs]
  have h1 := abs_cond_div_inv_sub_one_le_futureError hN hn u hEA_fut hB_pos
  rwa [div_sub_one hB_pos.ne', abs_div, abs_of_pos hB_pos, div_le_iff₀ hB_pos] at h1

/-- Boundedness above of the supremum defining $\psi_{\overline{\rho}_N}(n)$ for $2 \le N$ and
$1 \le n$. -/
theorem bddAbove_renyiExtPsiMixing {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    BddAbove { r : ℝ | ∃ (k : ℤ) (A B : Set (I × I)),
      MeasurableSet[renyiExtPastSigma N k] A ∧
      MeasurableSet[renyiExtFutureSigma N (k + (n : ℤ))] B ∧
      0 < (renyiExtMeasure N).real A ∧ 0 < (renyiExtMeasure N).real B ∧
      r = |(renyiExtMeasure N).real (A ∩ B) /
        ((renyiExtMeasure N).real A * (renyiExtMeasure N).real B) - 1| } :=
  ⟨_, upperBound_renyiExtPsiMixing hN hn⟩

/-- `Theorem \ref{th.4.2}` / `Corollary \ref{cor.4.3}` (lines 1110–1118, 1194–1196):
the $\psi$-mixing coefficients of the doubly infinite sequence $(\overline{a}_l)_{l \in \mathbb{Z}}$
under $\overline{\rho}_N$ equal those of $(a_n)_{n \in \mathbb{N}_+}$ under $\rho_N$. -/
theorem renyiExtPsiMixing_eq_renyiPsiMixing {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    renyiExtPsiMixing N n = renyiPsiMixing N (renyiMeasure N) n := by
  have := isProbabilityMeasure_renyiMeasure hN
  have := isProbabilityMeasure_renyiExtMeasure hN
  refine le_antisymm ?_ ?_
  · rw [renyiPsiMixing_renyiMeasure_eq hN hn, renyiExtPsiMixing_def]
    exact csSup_le ⟨|(renyiExtMeasure N).real (Set.univ ∩ Set.univ) /
        ((renyiExtMeasure N).real Set.univ * (renyiExtMeasure N).real Set.univ) - 1|,
        0, Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ,
        by simp [probReal_univ], by simp [probReal_univ], rfl⟩
      (upperBound_renyiExtPsiMixing hN hn)
  · rw [renyiPsiMixing_def]
    refine csSup_le ⟨|(renyiMeasure N).real (Set.univ ∩ Set.univ) /
        ((renyiMeasure N).real Set.univ * (renyiMeasure N).real Set.univ) - 1|,
        1, Set.univ, Set.univ, le_rfl, MeasurableSet.univ, MeasurableSet.univ,
        by simp [probReal_univ], by simp [probReal_univ], rfl⟩ ?_
    rintro r ⟨k, A, B, hk, hA, hB, hA_pos, hB_pos, rfl⟩
    have hA_meas : MeasurableSet A := renyiPastSigma_le N k A hA
    have hB_meas : MeasurableSet B := renyiFutureSigma_le N (k + n) B hB
    have hA_ext : MeasurableSet[renyiExtPastSigma N (k : ℤ)] (A ×ˢ Set.univ) := by
      have hcomap_le : MeasurableSpace.comap Prod.fst (renyiPastSigma N k) ≤
          renyiExtPastSigma N (k : ℤ) := by
        rw [renyiPastSigma_def, MeasurableSpace.comap_iSup, renyiExtPastSigma_def]
        refine iSup_le fun j ↦ ?_
        rw [MeasurableSpace.comap_comp]
        have hdig_eq : (renyiDigit N (j.1 + 1)) ∘ Prod.fst =
            renyiExtDigit N ((k : ℤ) - ((k - 1 - j.1 : ℕ) : ℤ)) := by
          ext p
          have hj : j.1 < k := j.2
          have hidx : (k : ℤ) - ((k - 1 - j.1 : ℕ) : ℤ) = ((j.1 + 1 : ℕ) : ℤ) := by omega
          rw [Function.comp_apply, hidx, renyiExtDigit_natCast N (by omega) p]
        rw [hdig_eq]
        exact le_iSup (fun m : ℕ ↦
          MeasurableSpace.comap (renyiExtDigit N ((k : ℤ) - (m : ℤ))) inferInstance)
          (k - 1 - j.1)
      exact hcomap_le _ ⟨A, hA, by ext ⟨x, y⟩; simp⟩
    have hB_ext : MeasurableSet[renyiExtFutureSigma N ((k : ℤ) + (n : ℤ))] (B ×ˢ Set.univ) := by
      rw [show (k : ℤ) + (n : ℤ) = ((k + n : ℕ) : ℤ) by push_cast; rfl]
      exact (measurableSet_renyiExtFutureSigma_natCast_iff N (by omega) (B ×ˢ Set.univ)).2
        ⟨B, hB, rfl⟩
    have hprod_inter : (A ×ˢ (Set.univ : Set I)) ∩ (B ×ˢ (Set.univ : Set I)) =
        (A ∩ B) ×ˢ (Set.univ : Set I) := by
      ext ⟨x, y⟩; simp
    have hle := le_csSup (bddAbove_renyiExtPsiMixing hN hn)
      ⟨(k : ℤ), A ×ˢ Set.univ, B ×ˢ Set.univ, hA_ext, hB_ext,
        by rwa [renyiExtMeasure_real_prod_univ hN hA_meas],
        by rwa [renyiExtMeasure_real_prod_univ hN hB_meas], rfl⟩
    rwa [hprod_inter, renyiExtMeasure_real_prod_univ hN (hA_meas.inter hB_meas),
      renyiExtMeasure_real_prod_univ hN hA_meas, renyiExtMeasure_real_prod_univ hN hB_meas] at hle

/-- Equivalence $\psi_{\overline{\rho}_N}(n) = \varepsilon_{N, n}$ for $2 \le N$ and $1 \le n$. -/
theorem renyiExtPsiMixing_eq_renyiFutureError {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    renyiExtPsiMixing N n = renyiFutureError N n := by
  rw [renyiExtPsiMixing_eq_renyiPsiMixing hN hn, renyiPsiMixing_renyiMeasure_eq hN hn]

end Papers.arxiv_2309_12649
end
