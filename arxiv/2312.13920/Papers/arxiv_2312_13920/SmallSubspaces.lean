module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_13920.ProductMeasures

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Independence.InfinitePi

/-!
# Shift-Invariant Product Measures Charging Small Sequence Subspaces

Criteria determining when a `weightedShiftSeq w`-invariant product probability measure
`shiftInvariantProduct w μ₀` on $\mathbb{K}^{\mathbb{N}}$ concentrates on or assigns measure zero
to $\ell_p(\mathbb{N}, \mathbb{K})$, $\ell_1(\mathbb{N}, \mathbb{K})$, $c_0(\mathbb{N},
\mathbb{K})$, and $\ell_\infty(\mathbb{N}, \mathbb{K})$, formalizing Section 6.2 of Grivaux,
Matheron, and Menet (*arXiv:2312.13920v1*) under standard Lean axioms.

## Main declarations

- `c0Set`, `measurableSet_c0Set`, `measurableSet_lpSet_top`: Borel measurability of $c_0$ and
  $\ell_\infty$ inside $\mathbb{K}^{\mathbb{N}}$.
- `shiftInvariantProduct_lpSet_one_of_tsum_tail_ne_top`,
  `shiftInvariantProduct_lpSet_one_of_summable_tail`: tail-probability criterion for charging
  $\ell_1$ with mass $1$.
- `shiftInvariantProduct_c0Set_eq_zero`, `isCompact_support_iff_exists_tail_eq_zero`,
  `shiftInvariantProduct_lpSet_top_eq_zero_of_forall_tail_pos`,
  `shiftInvariantProduct_lpSet_top_eq_zero`: zero-mass criteria on $c_0$ and $\ell_\infty$ when
  $\|w_0 \cdots w_{n-1}\| \not\to \infty$.
- `exists_pos_seq_shiftInvariantProduct_lp_one`: existence of positive scalar weights making
  `shiftInvariantProduct` charge $\ell_1$ for an arbitrary initial probability measure $\mu_0$.
- `liminf_norm_rpow_inv_le_one_of_isWeightSeq`, `liminf_enorm_rpow_inv_le_one_of_isWeightSeq`,
  `shiftInvariantProduct_lpSet_one_of_lt_liminf_enorm`,
  `shiftInvariantProduct_lpSet_one_of_lt_liminf`,
  `IsWeightSeq.shiftInvariantProduct_lpSet_one_of_lt_liminf`: geometric-tail and root-product
  `liminf` criteria for charging $\ell_1$.
- `shiftInvariantProduct_lpSet_one_of_log_tail_enorm`,
  `shiftInvariantProduct_lpSet_one_of_log_tail`,
  `tendsto_norm_weightProd_rpow_inv_atTop_of_one_lt_liminf`,
  `shiftInvariantProduct_lpSet_one_of_log_tail_term_enorm`,
  `shiftInvariantProduct_lpSet_one_of_log_tail_term`: logarithmic-tail criteria under both
  root-product and root-term `liminf` growth assumptions.

## Source correspondence

Corresponds to `Orthogonal-Shifts-Grivaux-Matheron-Menet.tex`
(`arXiv:2312.13920v1`), Section 6.2 (lines 1304–1352):
- Section 6.2 proposition (a)(b)(c) (lines 1307–1342):
  `shiftInvariantProduct_lpSet_eq_one_of_lintegral_lt_top` (in `ProductMeasures`),
  `shiftInvariantProduct_lpSet_one_of_tsum_tail_ne_top`, `shiftInvariantProduct_c0Set_eq_zero`,
  `shiftInvariantProduct_lpSet_top_eq_zero`.
- Section 6.2 first & second corollaries (lines 1344–1352):
  `exists_pos_seq_shiftInvariantProduct_lp_one`, `shiftInvariantProduct_lpSet_one_of_lt_liminf`,
  `IsWeightSeq.shiftInvariantProduct_lpSet_one_of_lt_liminf`,
  `shiftInvariantProduct_lpSet_one_of_log_tail`,
  `shiftInvariantProduct_lpSet_one_of_log_tail_term`.

## Formalization notes

None (formalization note on lines 1349–1352: the first sentence of the second corollary states the
growth condition on $\varliminf |w_1 \cdots w_n|^{1/n}$, whereas the second sentence writes
$\varliminf |w_n|^{1/n} > 1$; bounded `IsWeightSeq` sequences satisfy $\varliminf |w_n|^{1/n} \le
1$, while unbounded nonzero scalar sequences as in Section 6.2's main proposition satisfy
$\varliminf |w_n|^{1/n} > 1 \implies |w_1 \cdots w_n|^{1/n} \to \infty$; both formulations are
proved below).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13920

section SmallSubspaces

private lemma ofReal_norm_rpow_eq_enorm_rpow {𝕜 : Type*} [NormedField 𝕜] (t : 𝕜) {r : ℝ}
    (hr : 0 ≤ r) : ENNReal.ofReal (‖t‖ ^ r) = ‖t‖ₑ ^ r := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg t) hr, ofReal_norm]

/-- The subspace $c_0(\mathbb{N}, \mathbb{K}) = \{x \in \mathbb{K}^{\mathbb{N}} \mid x_n \to 0\}$
inside $\mathbb{K}^{\mathbb{N}}$. -/
def c0Set (𝕜 : Type*) [TopologicalSpace 𝕜] [Zero 𝕜] : Set (ℕ → 𝕜) :=
  {x | Tendsto x atTop (𝓝 0)}

lemma c0Set_def (𝕜 : Type*) [TopologicalSpace 𝕜] [Zero 𝕜] :
    c0Set 𝕜 = {x | Tendsto x atTop (𝓝 0)} := rfl

@[simp, grind =] lemma mem_c0Set_iff {𝕜 : Type*} [TopologicalSpace 𝕜] [Zero 𝕜] {x : ℕ → 𝕜} :
    x ∈ c0Set 𝕜 ↔ Tendsto x atTop (𝓝 0) := Iff.rfl

/-- `c0Set 𝕜` is a Borel measurable subset of $\mathbb{K}^{\mathbb{N}}$. -/
theorem measurableSet_c0Set {𝕜 : Type*} [NormedAddCommGroup 𝕜] [MeasurableSpace 𝕜]
    [OpensMeasurableSpace 𝕜] : MeasurableSet (c0Set 𝕜) := by
  have heq : c0Set 𝕜 = ⋂ m : ℕ, ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n),
      {x : ℕ → 𝕜 | ‖x n‖ ≤ 1 / ((m : ℝ) + 1)} := by
    ext x
    simp only [mem_c0Set_iff, Metric.tendsto_atTop, dist_zero_right, mem_iInter, mem_iUnion,
      mem_ofPred_eq]
    refine ⟨fun hx m ↦ ?_, fun hx ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := hx (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨N, fun n hn ↦ (hN n hn).le⟩
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hx m
      exact ⟨N, fun n hn ↦ (hN n hn).trans_lt hm⟩
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (continuous_norm.measurable.comp (measurable_pi_apply n)) measurable_const

/-- `lpSet 𝕜 ∞` is a Borel measurable subset of $\mathbb{K}^{\mathbb{N}}$. -/
theorem measurableSet_lpSet_top {𝕜 : Type*} [NormedAddCommGroup 𝕜] [MeasurableSpace 𝕜]
    [OpensMeasurableSpace 𝕜] : MeasurableSet (lpSet 𝕜 ∞) := by
  have heq : lpSet 𝕜 ∞ = ⋃ K : ℕ, ⋂ n : ℕ, {x : ℕ → 𝕜 | ‖x n‖ ≤ (K : ℝ)} := by
    ext x
    simp only [mem_lpSet_iff, memℓp_infty_iff, mem_iUnion, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨C, hC⟩ ↦ ⟨⌈C⌉₊, fun n ↦ (hC ⟨n, rfl⟩).trans (Nat.le_ceil C)⟩,
      fun ⟨K, hK⟩ ↦ ⟨K, by rintro _ ⟨n, rfl⟩; exact hK n⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun K ↦ MeasurableSet.iInter fun n ↦
    measurableSet_le (continuous_norm.measurable.comp (measurable_pi_apply n)) measurable_const

/-- If there exists a summable sequence of real numbers $\varepsilon_n$ such that
$\sum_{n=0}^\infty \mu_0(\{t \mid \|w_0 \cdots w_{n-1}\| \varepsilon_n < \|t\|\}) < \infty$, then
`shiftInvariantProduct w μ₀` assigns mass $1$ to $\ell_1$. -/
theorem shiftInvariantProduct_lpSet_one_of_tsum_tail_ne_top {𝕜 : Type*} [NormedField 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] {w : ℕ → 𝕜}
    (hw : ∀ n, w n ≠ 0) {ε : ℕ → ℝ} (hε_sum : Summable ε)
    (htail : ∑' n : ℕ, μ₀ {t : 𝕜 | ‖weightProd w n‖ * ε n < ‖t‖} ≠ ∞) :
    shiftInvariantProduct w μ₀ (lpSet 𝕜 1) = 1 := by
  let P : Measure (ℕ → 𝕜) := shiftInvariantProduct w μ₀
  let E : ℕ → Set (ℕ → 𝕜) := fun n ↦ {x : ℕ → 𝕜 | ε n < ‖x n‖}
  have hPE : ∀ n : ℕ, P (E n) = μ₀ {t : 𝕜 | ‖weightProd w n‖ * ε n < ‖t‖} := fun n ↦ by
    have hwp_pos : 0 < ‖weightProd w n‖ := norm_pos_iff.mpr (weightProd_ne_zero fun k _ ↦ hw k)
    have hmeas_gt : MeasurableSet {s : 𝕜 | ε n < ‖s‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have hpre : E n = (fun x : ℕ → 𝕜 ↦ x n) ⁻¹' {s : 𝕜 | ε n < ‖s‖} := rfl
    dsimp only [P]
    rw [hpre, ← Measure.map_apply (measurable_pi_apply n) hmeas_gt, shiftInvariantProduct_def,
      Measure.infinitePi_map_eval, shiftInvariantFactor_apply_preimage w μ₀ n hmeas_gt]
    congr 1; ext t
    simp only [mem_preimage, mem_ofPred_eq, norm_mul, norm_inv]
    rw [← div_eq_inv_mul, lt_div_iff₀' hwp_pos]
  have hbc : P (limsup E atTop) = 0 := by
    refine measure_limsup_atTop_eq_zero ?_
    simpa only [hPE] using htail
  have hae : ∀ᵐ x ∂P, x ∈ lpSet 𝕜 1 := by
    have hnot : ∀ᵐ x ∂P, x ∉ limsup E atTop := ae_iff.mpr (by simpa using hbc)
    refine hnot.mono fun x hx ↦ ?_
    have hev : ∀ᶠ n in atTop, ‖x n‖ ≤ ε n := by
      have hfreq : ¬ ∃ᶠ n in atTop, x ∈ E n := fun hf ↦ hx (mem_limsup_iff_frequently_mem.mpr hf)
      simpa only [E, mem_ofPred_eq, not_frequently, not_lt] using hfreq
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hsum_tail : Summable (fun k : ℕ ↦ ‖x (k + N)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ hN (k + N) (Nat.le_add_left N k)) ((summable_nat_add_iff N).mpr hε_sum)
    have hsum_x : Summable (fun n : ℕ ↦ ‖x n‖) := (summable_nat_add_iff N).mp hsum_tail
    simpa only [mem_lpSet_iff, ENNReal.toReal_one, Real.rpow_one]
      using (memℓp_gen_iff (p := 1) (by simp)).mpr (by simpa using hsum_x)
  exact (prob_compl_eq_zero_iff (measurableSet_lpSet ENNReal.one_ne_top)).mp hae

/-- Real-valued `Summable` tail version of `shiftInvariantProduct_lpSet_one_of_tsum_tail_ne_top`.
-/
theorem shiftInvariantProduct_lpSet_one_of_summable_tail {𝕜 : Type*} [NormedField 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] {w : ℕ → 𝕜}
    (hw : ∀ n, w n ≠ 0) {ε : ℕ → ℝ} (hε_sum : Summable ε)
    (htail : Summable (fun n : ℕ ↦ (μ₀ {t : 𝕜 | ‖weightProd w n‖ * ε n < ‖t‖}).toReal)) :
    shiftInvariantProduct w μ₀ (lpSet 𝕜 1) = 1 := by
  refine shiftInvariantProduct_lpSet_one_of_tsum_tail_ne_top hw hε_sum ?_
  have hfun : (fun n : ℕ ↦ μ₀ {t : 𝕜 | ‖weightProd w n‖ * ε n < ‖t‖}) =
      fun n : ℕ ↦ ENNReal.ofReal (μ₀ {t : 𝕜 | ‖weightProd w n‖ * ε n < ‖t‖}).toReal :=
    funext fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top μ₀ _)).symm
  rw [hfun, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) htail]
  exact ENNReal.ofReal_ne_top

private lemma exists_strictMono_norm_weightProd_le {𝕜 : Type*} [NormedField 𝕜] {w : ℕ → 𝕜}
    (hw : ∀ n, w n ≠ 0) (hnot : ¬ Tendsto (fun n : ℕ ↦ ‖weightProd w n‖) atTop atTop) :
    ∃ (M : ℝ) (φ : ℕ → ℕ), 0 < M ∧ StrictMono φ ∧ ∀ k : ℕ, ‖weightProd w (φ k)‖ ≤ M := by
  rw [tendsto_atTop_atTop] at hnot
  push Not at hnot
  obtain ⟨M, hM⟩ := hnot
  have hM_pos : 0 < M := by
    obtain ⟨a, _, ha⟩ := hM 0
    exact (norm_pos_iff.mpr (weightProd_ne_zero fun k _ ↦ hw k)).trans ha
  let φ : ℕ → ℕ := fun k ↦ Nat.recOn k (hM 0).choose fun _ prev ↦ (hM (prev + 1)).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ (hM (φ k + 1)).choose_spec.1
  have hφ_le : ∀ k : ℕ, ‖weightProd w (φ k)‖ ≤ M := fun k ↦ by
    cases k with
    | zero => exact (hM 0).choose_spec.2.le
    | succ j => exact (hM (φ j + 1)).choose_spec.2.le
  exact ⟨M, φ, hM_pos, hφ_mono, hφ_le⟩

private lemma infinitePi_forall_norm_subseq_eq_zero {𝕜 : Type*} [NormedField 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : ℕ → Measure 𝕜} [∀ n, IsProbabilityMeasure (ν n)]
    {φ : ℕ → ℕ} (hφ : Function.Injective φ) {δ : ℝ} {q : ℝ≥0∞} (hq : q < 1)
    (hbound : ∀ k : ℕ, ν (φ k) {s : 𝕜 | ‖s‖ ≤ δ} ≤ q) :
    Measure.infinitePi ν {x : ℕ → 𝕜 | ∀ k : ℕ, ‖x (φ k)‖ ≤ δ} = 0 := by
  let S := {x : ℕ → 𝕜 | ∀ k : ℕ, ‖x (φ k)‖ ≤ δ}
  have hle_pow : ∀ L : ℕ, Measure.infinitePi ν S ≤ q ^ L := fun L ↦ by
    have hsub : S ⊆ Set.pi ((Finset.range L).image φ) (fun _ ↦ {s : 𝕜 | ‖s‖ ≤ δ}) := by
      intro x hx n hn
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hn
      exact hx k
    have hmeas : MeasurableSet {s : 𝕜 | ‖s‖ ≤ δ} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    calc Measure.infinitePi ν S
        ≤ Measure.infinitePi ν (Set.pi ((Finset.range L).image φ) fun _ ↦ {s : 𝕜 | ‖s‖ ≤ δ}) :=
          measure_mono hsub
      _ = ∏ k ∈ Finset.range L, ν (φ k) {s : 𝕜 | ‖s‖ ≤ δ} := by
          rw [Measure.infinitePi_pi _ fun _ _ ↦ hmeas, Finset.prod_image hφ.injOn]
      _ ≤ ∏ _k ∈ Finset.range L, q := Finset.prod_le_prod fun k _ ↦ hbound k
      _ = q ^ L := by rw [Finset.prod_const, Finset.card_range]
  exact nonpos_iff_eq_zero.mp <| ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    (Eventually.of_forall hle_pow)

/-- If $\|w_0 \cdots w_{n-1}\| \not\to \infty$ and $\mu_0 \ne \delta_0$, then
`shiftInvariantProduct w μ₀` assigns measure $0$ to $c_0(\mathbb{N}, \mathbb{K})$. -/
theorem shiftInvariantProduct_c0Set_eq_zero {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (hnot : ¬ Tendsto (fun n : ℕ ↦ ‖weightProd w n‖) atTop atTop) (hμ₀ : μ₀ ≠ Measure.dirac 0) :
    shiftInvariantProduct w μ₀ (c0Set 𝕜) = 0 := by
  obtain ⟨M, φ, hM_pos, hφ_mono, hφ_le⟩ := exists_strictMono_norm_weightProd_le hw hnot
  have hcompl_pos : μ₀ ({0} : Set 𝕜)ᶜ ≠ 0 := by
    have hlt1 : μ₀ {0} < 1 := lt_of_le_of_ne prob_le_one (mt probMeasure_eq_dirac_iff.mpr hμ₀)
    rw [measure_compl (measurableSet_singleton 0) (measure_ne_top μ₀ _), measure_univ]
    exact (tsub_pos_iff_lt.mpr hlt1).ne'
  have hcover0 : ({0} : Set 𝕜)ᶜ ⊆ ⋃ m : ℕ, {t : 𝕜 | 1 / ((m : ℝ) + 1) < ‖t‖} := by
    intro t ht
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (mem_compl_singleton_iff.mp ht))
    exact mem_iUnion.mpr ⟨m, hm⟩
  have hnot_all0 : ¬ ∀ m : ℕ, μ₀ {t : 𝕜 | 1 / ((m : ℝ) + 1) < ‖t‖} = 0 := fun hall ↦
    hcompl_pos (measure_mono_null hcover0 (measure_iUnion_null hall))
  push Not at hnot_all0
  obtain ⟨m, hm_pos⟩ := hnot_all0
  let r₀ : ℝ := 1 / ((m : ℝ) + 1)
  let δ : ℝ := r₀ / M
  have hδ_pos : 0 < δ := div_pos (by positivity) hM_pos
  let q : ℝ≥0∞ := μ₀ {t : 𝕜 | ‖t‖ ≤ r₀}
  have hq_lt_one : q < 1 := by
    have hmeas_le : MeasurableSet {t : 𝕜 | ‖t‖ ≤ r₀} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    have hcompl_eq : ({t : 𝕜 | ‖t‖ ≤ r₀})ᶜ = {t : 𝕜 | r₀ < ‖t‖} := by ext t; simp
    have hadd := measure_add_measure_compl (μ := μ₀) hmeas_le
    rw [hcompl_eq, measure_univ] at hadd
    refine lt_of_le_of_ne prob_le_one fun hq1 ↦ hm_pos ?_
    dsimp only [q] at hq1
    rw [hq1] at hadd
    exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (hadd.trans (add_zero 1).symm)
  have hfactor_le : ∀ k : ℕ, shiftInvariantFactor w μ₀ (φ k) {s : 𝕜 | ‖s‖ ≤ δ} ≤ q := fun k ↦ by
    have hwp_pos : 0 < ‖weightProd w (φ k)‖ :=
      norm_pos_iff.mpr (weightProd_ne_zero fun j _ ↦ hw j)
    rw [shiftInvariantFactor_apply_preimage w μ₀ (φ k)
      (isClosed_le continuous_norm continuous_const).measurableSet]
    refine measure_mono fun t ht ↦ ?_
    simp only [mem_preimage, mem_ofPred_eq, norm_mul, norm_inv] at ht ⊢
    rw [← div_eq_inv_mul, div_le_iff₀' hwp_pos] at ht
    exact ht.trans ((mul_le_mul_of_nonneg_right (hφ_le k) hδ_pos.le).trans_eq
      (mul_div_cancel₀ r₀ hM_pos.ne'))
  have hc0_sub : c0Set 𝕜 ⊆ ⋃ K : ℕ, {x : ℕ → 𝕜 | ∀ j : ℕ, ‖x (φ (K + j))‖ ≤ δ} := by
    intro x hx
    have hsub : Tendsto (fun k : ℕ ↦ x (φ k)) atTop (𝓝 0) := hx.comp hφ_mono.tendsto_atTop
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hsub) δ hδ_pos
    exact mem_iUnion.mpr ⟨K, fun j ↦ by
      simpa only [dist_zero_right] using (hK (K + j) (Nat.le_add_right K j)).le⟩
  refine measure_mono_null hc0_sub (measure_iUnion_null fun K ↦ ?_)
  exact infinitePi_forall_norm_subseq_eq_zero (hφ_mono.injective.comp (add_right_injective K))
    hq_lt_one fun j ↦ hfactor_le (K + j)

/-- On an `RCLike` scalar field $\mathbb{K}$, $\mu_0$ has compact topological support if and only
if $\mu_0(\{t \mid R < \|t\|\}) = 0$ for some radius $R \in \mathbb{R}$. -/
theorem isCompact_support_iff_exists_tail_eq_zero {𝕜 : Type*} [RCLike 𝕜] (μ₀ : Measure 𝕜) :
    IsCompact μ₀.support ↔ ∃ R : ℝ, μ₀ {t : 𝕜 | R < ‖t‖} = 0 := by
  constructor
  · intro hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : 𝕜)
    refine ⟨R, measure_mono_null ?_ Measure.measure_compl_support⟩
    intro t (ht : R < ‖t‖) (ht_supp : t ∈ μ₀.support)
    have hle : ‖t‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR ht_supp
    exact not_lt.mpr hle ht
  · rintro ⟨R, hR⟩
    have hsub : μ₀.support ⊆ Metric.closedBall (0 : 𝕜) R := by
      refine Measure.support_subset_of_isClosed Metric.isClosed_closedBall ?_
      rw [mem_ae_iff]
      have hcompl : (Metric.closedBall (0 : 𝕜) R)ᶜ = {t : 𝕜 | R < ‖t‖} := by
        ext t; simp [Metric.mem_closedBall]
      rwa [hcompl]
    exact (isCompact_closedBall (0 : 𝕜) R).of_isClosed_subset Measure.isClosed_support hsub

/-- If $\|w_0 \cdots w_{n-1}\| \not\to \infty$ and $\mu_0(\{t \mid R < \|t\|\}) > 0$ for every
$R \in \mathbb{R}$, then `shiftInvariantProduct w μ₀` assigns measure $0$ to $\ell_\infty$. -/
theorem shiftInvariantProduct_lpSet_top_eq_zero_of_forall_tail_pos {𝕜 : Type*} [NormedField 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] {w : ℕ → 𝕜}
    (hw : ∀ n, w n ≠ 0) (hnot : ¬ Tendsto (fun n : ℕ ↦ ‖weightProd w n‖) atTop atTop)
    (htail_pos : ∀ R : ℝ, 0 < μ₀ {t : 𝕜 | R < ‖t‖}) :
    shiftInvariantProduct w μ₀ (lpSet 𝕜 ∞) = 0 := by
  obtain ⟨M, φ, _, hφ_mono, hφ_le⟩ := exists_strictMono_norm_weightProd_le hw hnot
  have hcover : lpSet 𝕜 ∞ ⊆ ⋃ K : ℕ, {x : ℕ → 𝕜 | ∀ k : ℕ, ‖x (φ k)‖ ≤ (K : ℝ)} := by
    intro x hx
    obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hx
    exact mem_iUnion.mpr ⟨⌈C⌉₊, fun k ↦ (hC ⟨φ k, rfl⟩).trans (Nat.le_ceil C)⟩
  refine measure_mono_null hcover (measure_iUnion_null fun K ↦ ?_)
  let q : ℝ≥0∞ := μ₀ {t : 𝕜 | ‖t‖ ≤ M * (K : ℝ)}
  have hq_lt_one : q < 1 := by
    have hmeas_le : MeasurableSet {t : 𝕜 | ‖t‖ ≤ M * (K : ℝ)} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    have hcompl_eq : ({t : 𝕜 | ‖t‖ ≤ M * (K : ℝ)})ᶜ = {t : 𝕜 | M * (K : ℝ) < ‖t‖} := by
      ext t; simp
    have hadd := measure_add_measure_compl (μ := μ₀) hmeas_le
    rw [hcompl_eq, measure_univ] at hadd
    refine lt_of_le_of_ne prob_le_one fun hq1 ↦ (htail_pos (M * (K : ℝ))).ne' ?_
    dsimp only [q] at hq1
    rw [hq1] at hadd
    exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (hadd.trans (add_zero 1).symm)
  refine infinitePi_forall_norm_subseq_eq_zero hφ_mono.injective hq_lt_one fun k ↦ ?_
  have hwp_pos : 0 < ‖weightProd w (φ k)‖ := norm_pos_iff.mpr (weightProd_ne_zero fun j _ ↦ hw j)
  rw [shiftInvariantFactor_apply_preimage w μ₀ (φ k)
    (isClosed_le continuous_norm continuous_const).measurableSet]
  refine measure_mono fun t ht ↦ ?_
  simp only [mem_preimage, mem_ofPred_eq, norm_mul, norm_inv] at ht ⊢
  rw [← div_eq_inv_mul, div_le_iff₀' hwp_pos] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (hφ_le k) (Nat.cast_nonneg K))

/-- If $\|w_0 \cdots w_{n-1}\| \not\to \infty$ and $\mu_0$ does not have compact support on
$\mathbb{K}$, then `shiftInvariantProduct w μ₀` assigns measure $0$ to $\ell_\infty$. -/
theorem shiftInvariantProduct_lpSet_top_eq_zero {𝕜 : Type*} [RCLike 𝕜] {μ₀ : Measure 𝕜}
    [IsProbabilityMeasure μ₀] {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (hnot : ¬ Tendsto (fun n : ℕ ↦ ‖weightProd w n‖) atTop atTop)
    (hsupp : ¬ IsCompact μ₀.support) :
    shiftInvariantProduct w μ₀ (lpSet 𝕜 ∞) = 0 := by
  rw [isCompact_support_iff_exists_tail_eq_zero] at hsupp
  push Not at hsupp
  exact shiftInvariantProduct_lpSet_top_eq_zero_of_forall_tail_pos hw hnot fun R ↦
    pos_iff_ne_zero.mpr (hsupp R)

/-- For every Borel probability measure $\mu_0$ on $\mathbb{K}$, there exists a sequence of
strictly positive real numbers $w : \mathbb{N} \to \mathbb{R}$ such that
`shiftInvariantProduct (fun n ↦ (w n : 𝕜)) μ₀` assigns mass $1$ to $\ell_1$. -/
theorem exists_pos_seq_shiftInvariantProduct_lp_one {𝕜 : Type*} [RCLike 𝕜]
    (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] :
    ∃ w : ℕ → ℝ, (∀ n, 0 < w n) ∧
      shiftInvariantProduct (fun n ↦ (w n : 𝕜)) μ₀ (lpSet 𝕜 1) = 1 := by
  have hex_X : ∀ n : ℕ, ∃ X : ℝ, 0 < X ∧ μ₀ {t : 𝕜 | X < ‖t‖} ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    have hanti : Antitone (fun m : ℕ ↦ {t : 𝕜 | (m : ℝ) < ‖t‖}) := by
      intro a b hab t (ht : (b : ℝ) < ‖t‖)
      exact lt_of_le_of_lt (Nat.cast_le.mpr hab) ht
    have hempty : (⋂ m : ℕ, {t : 𝕜 | (m : ℝ) < ‖t‖}) = ∅ := by
      ext t
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact ⟨⌈‖t‖⌉₊, Nat.le_ceil ‖t‖⟩
    have htend : Tendsto (fun m : ℕ ↦ μ₀ {t : 𝕜 | (m : ℝ) < ‖t‖}) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop
        (fun m ↦ ((isOpen_lt continuous_const continuous_norm).measurableSet).nullMeasurableSet)
        hanti ⟨0, measure_ne_top μ₀ _⟩
      rwa [hempty, measure_empty] at h
    have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ n :=
      ENNReal.pow_pos (by simp) n
    obtain ⟨m, hm⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hpos))
    refine ⟨(m : ℝ) + 1, by positivity, ?_⟩
    refine (measure_mono ?_).trans (hm m le_rfl).le
    intro t (ht : (m : ℝ) + 1 < ‖t‖)
    change (m : ℝ) < ‖t‖
    linarith
  choose X hX_pos hX_le using hex_X
  let P : ℕ → ℝ := fun n ↦ Nat.recOn n 1 fun k prev ↦ max prev (2 ^ (k + 1) * X (k + 1))
  have hP_pos : ∀ n : ℕ, 0 < P n := fun n ↦ by
    induction n with
    | zero => exact zero_lt_one
    | succ k ih => exact lt_max_of_lt_left ih
  let w : ℕ → ℝ := fun n ↦ P (n + 1) / P n
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ div_pos (hP_pos (n + 1)) (hP_pos n)
  have hwp_eq : ∀ n : ℕ, weightProd w n = P n := fun n ↦ by
    induction n with
    | zero => simp [P]
    | succ k ih =>
      rw [weightProd_succ, ih]
      exact mul_div_cancel₀ (P (k + 1)) (hP_pos k).ne'
  have hw_ne_zero : ∀ n : ℕ, ((w n : ℝ) : 𝕜) ≠ 0 := fun n ↦
    RCLike.ofReal_ne_zero.mpr (hw_pos n).ne'
  have hnorm_wp : ∀ n : ℕ, ‖weightProd (fun k ↦ (w k : 𝕜)) n‖ = P n := fun n ↦ by
    rw [norm_weightProd]
    have hterm : ∀ k : ℕ, ‖(w k : 𝕜)‖ = w k := fun k ↦ by
      rw [RCLike.norm_ofReal, abs_of_pos (hw_pos k)]
    simp_rw [hterm, ← weightProd_def, hwp_eq]
  refine ⟨w, hw_pos, shiftInvariantProduct_lpSet_one_of_tsum_tail_ne_top hw_ne_zero
    (ε := fun n ↦ (1 / 2 : ℝ) ^ n) summable_geometric_two ?_⟩
  have hle_geom : ∀ n : ℕ,
      μ₀ {t : 𝕜 | ‖weightProd (fun k ↦ (w k : 𝕜)) n‖ * (1 / 2 : ℝ) ^ n < ‖t‖} ≤
        if n = 0 then 1 else (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    rcases n with _ | k
    · simp [prob_le_one]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, hnorm_wp]
      have hge : X (k + 1) ≤ P (k + 1) * (1 / 2 : ℝ) ^ (k + 1) := by
        have h1 : 2 ^ (k + 1) * X (k + 1) ≤ P (k + 1) := le_max_right _ _
        calc X (k + 1) = (2 ^ (k + 1) * X (k + 1)) * (1 / 2 : ℝ) ^ (k + 1) := by
              rw [mul_comm (2 ^ (k + 1)), mul_assoc, ← mul_pow,
                mul_one_div_cancel (by norm_num), one_pow, mul_one]
          _ ≤ P (k + 1) * (1 / 2 : ℝ) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
      refine (measure_mono ?_).trans (hX_le (k + 1))
      intro t (ht : P (k + 1) * (1 / 2 : ℝ) ^ (k + 1) < ‖t‖)
      exact lt_of_le_of_lt hge ht
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle_geom)
  have hsplit : (∑' n : ℕ, if n = 0 then (1 : ℝ≥0∞) else (1 / 2 : ℝ≥0∞) ^ n) ≤
      1 + ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n := by
    have hterm : ∀ n : ℕ, (if n = 0 then (1 : ℝ≥0∞) else (1 / 2 : ℝ≥0∞) ^ n) ≤
        (if n = 0 then (1 : ℝ≥0∞) else 0) + (1 / 2 : ℝ≥0∞) ^ n := fun n ↦ by
      by_cases hn : n = 0 <;> simp [hn]
    exact (tsum_le_tsum hterm).trans_eq (by rw [tsum_add, tsum_ite_eq])
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ?_⟩) hsplit
  rw [ENNReal.tsum_geometric]
  norm_num

/-! #### Root-product vs. root-term asymptotics and the second corollary -/

/-- Lower-boundedness guard on `ℝ` for `‖weightProd w n‖ ^ (1 / (n : ℝ))`. -/
theorem isBoundedUnder_ge_norm_weightProd_rpow_inv {𝕜 : Type*} [NormedField 𝕜] (w : ℕ → 𝕜) :
    IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ ‖weightProd w n‖ ^ (1 / (n : ℝ))) :=
  isBoundedUnder_of ⟨0, fun _ ↦ by positivity⟩

/-- Coboundedness guard on `ℝ` for `‖weightProd w n‖ ^ (1 / (n : ℝ))` when `IsWeightSeq w`. -/
theorem IsWeightSeq.isCoboundedUnder_ge_norm_weightProd_rpow_inv {𝕜 : Type*} [NormedField 𝕜]
    {w : ℕ → 𝕜} (hw : IsWeightSeq w) :
    IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ ‖weightProd w n‖ ^ (1 / (n : ℝ))) := by
  obtain ⟨M, _, hM⟩ := hw.exists_norm_le
  refine isCoboundedUnder_ge_of_le atTop (x := max M 1) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hprod_le : ‖weightProd w n‖ ≤ (max M 1) ^ n := by
      rw [norm_weightProd]
      calc ∏ k ∈ Finset.range n, ‖w k‖
          ≤ ∏ _k ∈ Finset.range n, max M 1 :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              fun k _ ↦ (hM k).trans (le_max_left M 1)
        _ = (max M 1) ^ n := by rw [Finset.prod_const, Finset.card_range]
    calc ‖weightProd w n‖ ^ (1 / (n : ℝ))
        ≤ ((max M 1) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (norm_nonneg _) hprod_le (by positivity)
      _ = max M 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]

/-- Every bounded weight sequence `IsWeightSeq w` satisfies
$\varliminf_{n \to \infty} \|w_n\|^{1/n} \le 1$ on `ℝ`. -/
theorem liminf_norm_rpow_inv_le_one_of_isWeightSeq {𝕜 : Type*} [NormedField 𝕜] {w : ℕ → 𝕜}
    (hw : IsWeightSeq w) :
    liminf (fun n : ℕ ↦ ‖w n‖ ^ (1 / (n : ℝ))) atTop ≤ 1 := by
  obtain ⟨M, _, hM⟩ := hw.exists_norm_le
  let B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have htend : Tendsto (fun n : ℕ ↦ B ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have h0 := (Real.continuousAt_const_rpow hB_pos.ne').tendsto.comp
      tendsto_one_div_atTop_nhds_zero_nat
    rwa [Real.rpow_zero] at h0
  have hbound : ∀ n : ℕ, ‖w n‖ ^ (1 / (n : ℝ)) ≤ B ^ (1 / (n : ℝ)) := fun n ↦
    Real.rpow_le_rpow (norm_nonneg _) ((hM n).trans (le_max_left M 1)) (by positivity)
  have hlim_le : liminf (fun n : ℕ ↦ ‖w n‖ ^ (1 / (n : ℝ))) atTop ≤
      liminf (fun n : ℕ ↦ B ^ (1 / (n : ℝ))) atTop :=
    liminf_le_liminf (Eventually.of_forall hbound)
      (isBoundedUnder_of ⟨0, fun _ ↦ by positivity⟩)
      (htend.isBoundedUnder_le.isCoboundedUnder_ge)
  exact hlim_le.trans_eq htend.liminf_eq

/-- Extended-norm counterpart of `liminf_norm_rpow_inv_le_one_of_isWeightSeq` in `ℝ≥0∞`. -/
theorem liminf_enorm_rpow_inv_le_one_of_isWeightSeq {𝕜 : Type*} [NormedField 𝕜] {w : ℕ → 𝕜}
    (hw : IsWeightSeq w) :
    liminf (fun n : ℕ ↦ ‖w n‖ₑ ^ (1 / (n : ℝ))) atTop ≤ 1 := by
  obtain ⟨M, _, hM⟩ := hw.exists_norm_le
  let B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (B ^ (1 / (n : ℝ)))) atTop (𝓝 1) := by
    have h0 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuousAt_const_rpow hB_pos.ne').tendsto.comp tendsto_one_div_atTop_nhds_zero_nat)
    rwa [Real.rpow_zero, ENNReal.ofReal_one] at h0
  have hle : ∀ n : ℕ, ‖w n‖ₑ ^ (1 / (n : ℝ)) ≤ ENNReal.ofReal (B ^ (1 / (n : ℝ))) := fun n ↦ by
    rw [← ofReal_norm_rpow_eq_enorm_rpow _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (norm_nonneg _) ((hM n).trans (le_max_left M 1)) (by positivity))
  exact (liminf_le_liminf (Eventually.of_forall hle)).trans_eq htend.liminf_eq

private lemma ennrpow_liminf_gt_of_real_liminf_gt {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) {C : ℝ}
    (hC_nn : 0 ≤ C) (hlim : C < liminf f atTop) :
    ENNReal.ofReal C < liminf (fun n : ℕ ↦ ENNReal.ofReal (f n)) atTop := by
  have hpos_lim : 0 < liminf f atTop := lt_of_le_of_lt hC_nn hlim
  let ρ : ℝ := (C + liminf f atTop) / 2
  have hCρ : C < ρ := by dsimp only [ρ]; linarith
  have hρ_lim : ρ < liminf f atTop := by dsimp only [ρ]; linarith
  have hev : ∀ᶠ n in atTop, ρ < f n :=
    eventually_lt_of_lt_liminf hρ_lim (isBoundedUnder_of ⟨0, hf_nn⟩)
  have hle : ENNReal.ofReal ρ ≤ liminf (fun n : ℕ ↦ ENNReal.ofReal (f n)) atTop :=
    le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (x := ⊤) fun _ ↦ le_top)
      (hev.mono fun _ hn ↦ ENNReal.ofReal_le_ofReal hn.le)
  exact ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hC_nn hCρ)).mpr hCρ).trans_le hle

/-- If $\sum_{n=0}^\infty \mu_0(\{t \mid C^n < \|t\|\}) < \infty$ ($C > 0$) and
$\varliminf_{n \to \infty} \|w_0 \cdots w_{n-1}\|_{\mathrm{e}}^{1/n} > C$ in `ℝ≥0∞`, then
`shiftInvariantProduct w μ₀` assigns mass $1$ to $\ell_1$. -/
theorem shiftInvariantProduct_lpSet_one_of_lt_liminf_enorm {𝕜 : Type*} [NormedField 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] {C : ℝ}
    (hC_pos : 0 < C) (hC_sum : ∑' n : ℕ, μ₀ {t : 𝕜 | C ^ n < ‖t‖} ≠ ∞) {w : ℕ → 𝕜}
    (hw : ∀ n, w n ≠ 0)
    (hlim : ENNReal.ofReal C < liminf (fun n : ℕ ↦ ‖weightProd w n‖ₑ ^ (1 / (n : ℝ))) atTop) :
    shiftInvariantProduct w μ₀ (lpSet 𝕜 1) = 1 := by
  let L : ℝ≥0∞ := liminf (fun n : ℕ ↦ ‖weightProd w n‖ₑ ^ (1 / (n : ℝ))) atTop
  obtain ⟨ρ, hCρ, hρ_lt⟩ : ∃ ρ : ℝ, C < ρ ∧
      ENNReal.ofReal ρ < liminf (fun n : ℕ ↦ ‖weightProd w n‖ₑ ^ (1 / (n : ℝ))) atTop := by
    rcases eq_or_ne L ∞ with htop | hne
    · refine ⟨C + 1, by linarith, ?_⟩
      change ENNReal.ofReal (C + 1) < L
      rw [htop]
      exact ENNReal.ofReal_lt_top
    · have hCL : C < L.toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal hC_pos.le hne).mp hlim
      have hL_pos : 0 < L.toReal := lt_trans hC_pos hCL
      refine ⟨(C + L.toReal) / 2, by linarith, ?_⟩
      change ENNReal.ofReal ((C + L.toReal) / 2) < L
      calc ENNReal.ofReal ((C + L.toReal) / 2)
          < ENNReal.ofReal L.toReal := (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (by linarith)
        _ = L := ENNReal.ofReal_toReal hne
  have hρ_pos : 0 < ρ := hC_pos.trans hCρ
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_lt_of_lt_liminf hρ_lt (isBoundedUnder_of ⟨0, fun _ ↦ bot_le⟩))
  let ε : ℕ → ℝ := fun n ↦ (C / ρ) ^ n
  have hε_sum : Summable ε :=
    summable_geometric_of_lt_one (by positivity) ((div_lt_one hρ_pos).mpr hCρ)
  refine shiftInvariantProduct_lpSet_one_of_summable_tail hw hε_sum ?_
  let M : ℕ := max N 1
  have hC_sum_real : Summable (fun k : ℕ ↦ (μ₀ {t : 𝕜 | C ^ (k + M) < ‖t‖}).toReal) :=
    (summable_nat_add_iff M).mpr (ENNReal.summable_toReal hC_sum)
  refine (summable_nat_add_iff M).mp
    (Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_) hC_sum_real)
  have hn_ge_N : N ≤ k + M := (le_max_left N 1).trans (Nat.le_add_left M k)
  have hn_pos : 0 < ((k + M : ℕ) : ℝ) :=
    Nat.cast_pos.mpr
      (lt_of_lt_of_le zero_lt_one ((le_max_right N 1).trans (Nat.le_add_left M k)))
  have hlt_n := hN (k + M) hn_ge_N
  rw [← ofReal_norm_rpow_eq_enorm_rpow _ (by positivity)] at hlt_n
  have hrpow : ρ < ‖weightProd w (k + M)‖ ^ (1 / ((k + M : ℕ) : ℝ)) :=
    (ENNReal.ofReal_lt_ofReal_iff
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (weightProd_ne_zero fun j _ ↦ hw j)) _)).mp hlt_n
  have hpow_le : ρ ^ (k + M) ≤ ‖weightProd w (k + M)‖ := by
    have h1 := Real.rpow_le_rpow hρ_pos.le hrpow.le hn_pos.le
    rwa [Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      one_div_mul_cancel hn_pos.ne', Real.rpow_one] at h1
  have hprod_ge : C ^ (k + M) ≤ ‖weightProd w (k + M)‖ * ε (k + M) := by
    calc C ^ (k + M) = ρ ^ (k + M) * (C / ρ) ^ (k + M) := by
          rw [← mul_pow, mul_div_cancel₀ C hρ_pos.ne']
      _ ≤ ‖weightProd w (k + M)‖ * ε (k + M) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
  exact ENNReal.toReal_mono (measure_ne_top μ₀ _) <|
    measure_mono fun t (ht : ‖weightProd w (k + M)‖ * ε (k + M) < ‖t‖) ↦
      lt_of_le_of_lt hprod_ge ht

/-- Real `liminf` form: if $C > 0$, $\sum_{n=0}^\infty \mu_0(\{t \mid C^n < \|t\|\}) < \infty$,
and $\varliminf_{n \to \infty} \|w_0 \cdots w_{n-1}\|^{1/n} > C$ on `ℝ`, then
`shiftInvariantProduct w μ₀ (lpSet 𝕜 1) = 1`. -/
theorem shiftInvariantProduct_lpSet_one_of_lt_liminf {𝕜 : Type*} [NormedField 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] {C : ℝ}
    (hC_pos : 0 < C) (hC_sum : ∑' n : ℕ, μ₀ {t : 𝕜 | C ^ n < ‖t‖} ≠ ∞) {w : ℕ → 𝕜}
    (hw : ∀ n, w n ≠ 0)
    (hlim : C < liminf (fun n : ℕ ↦ ‖weightProd w n‖ ^ (1 / (n : ℝ))) atTop) :
    shiftInvariantProduct w μ₀ (lpSet 𝕜 1) = 1 := by
  refine shiftInvariantProduct_lpSet_one_of_lt_liminf_enorm hC_pos hC_sum hw ?_
  have h := ennrpow_liminf_gt_of_real_liminf_gt
    (f := fun n : ℕ ↦ ‖weightProd w n‖ ^ (1 / (n : ℝ))) (fun _ ↦ by positivity) hC_pos.le hlim
  have hfun : (fun n : ℕ ↦ ENNReal.ofReal (‖weightProd w n‖ ^ (1 / (n : ℝ)))) =
      fun n : ℕ ↦ ‖weightProd w n‖ₑ ^ (1 / (n : ℝ)) :=
    funext fun n ↦ ofReal_norm_rpow_eq_enorm_rpow _ (by positivity)
  rwa [hfun] at h

/-- Specialization to a bounded weight sequence `IsWeightSeq w` for arbitrary $C \in \mathbb{R}$.
-/
theorem IsWeightSeq.shiftInvariantProduct_lpSet_one_of_lt_liminf {𝕜 : Type*} [NormedField 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] {C : ℝ}
    (hC_sum : ∑' n : ℕ, μ₀ {t : 𝕜 | C ^ n < ‖t‖} ≠ ∞) {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    (hlim : C < liminf (fun n : ℕ ↦ ‖weightProd w n‖ ^ (1 / (n : ℝ))) atTop) :
    shiftInvariantProduct w μ₀ (lpSet 𝕜 1) = 1 := by
  rcases lt_trichotomy C 0 with hneg | rfl | hpos
  · exfalso
    have h1 : ∀ k : ℕ, (1 : ℝ≥0∞) ≤ μ₀ {t : 𝕜 | C ^ (2 * k + 1) < ‖t‖} := fun k ↦ by
      have huniv : {t : 𝕜 | C ^ (2 * k + 1) < ‖t‖} = univ :=
        eq_univ_of_forall fun t ↦ ((Odd.pow_neg ⟨k, rfl⟩ hneg).trans_le (norm_nonneg t))
      rw [huniv, measure_univ]
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := by intro a b h; dsimp at h; omega
    have hle_K : ∀ K : ℕ, (K : ℝ≥0∞) ≤ ∑' n : ℕ, μ₀ {t : 𝕜 | C ^ n < ‖t‖} := fun K ↦ by
      calc (K : ℝ≥0∞) = ∑ _k ∈ Finset.range K, (1 : ℝ≥0∞) := by simp
        _ ≤ ∑ k ∈ Finset.range K, μ₀ {t : 𝕜 | C ^ (2 * k + 1) < ‖t‖} :=
            Finset.sum_le_sum fun k _ ↦ h1 k
        _ = ∑ n ∈ (Finset.range K).image (fun k ↦ 2 * k + 1), μ₀ {t : 𝕜 | C ^ n < ‖t‖} :=
            (Finset.sum_image (f := fun n ↦ μ₀ {t : 𝕜 | C ^ n < ‖t‖}) hinj.injOn).symm
        _ ≤ ∑' n : ℕ, μ₀ {t : 𝕜 | C ^ n < ‖t‖} :=
            CompleteLattice.summable.sum_le_tsum _ fun _ _ ↦ bot_le
    obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hC_sum
    have hlt_K1 : ∑' n : ℕ, μ₀ {t : 𝕜 | C ^ n < ‖t‖} < ((K + 1 : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact hK.trans (ENNReal.lt_add_right (ENNReal.natCast_ne_top K) one_ne_zero)
    exact not_le_of_gt hlt_K1 (hle_K (K + 1))
  · have hzero_tail : μ₀ {t : 𝕜 | 0 < ‖t‖} = 0 := by
      by_contra hne
      have h1 : ∀ k : ℕ, μ₀ {t : 𝕜 | 0 < ‖t‖} ≤ μ₀ {t : 𝕜 | (0 : ℝ) ^ (k + 1) < ‖t‖} :=
        fun k ↦ by simp
      have hle_K : ∀ K : ℕ, (K : ℝ≥0∞) * μ₀ {t : 𝕜 | 0 < ‖t‖} ≤
          ∑' n : ℕ, μ₀ {t : 𝕜 | (0 : ℝ) ^ n < ‖t‖} := fun K ↦ by
        calc (K : ℝ≥0∞) * μ₀ {t : 𝕜 | 0 < ‖t‖}
            = ∑ _k ∈ Finset.range K, μ₀ {t : 𝕜 | 0 < ‖t‖} := by simp
          _ ≤ ∑ k ∈ Finset.range K, μ₀ {t : 𝕜 | (0 : ℝ) ^ (k + 1) < ‖t‖} :=
              Finset.sum_le_sum fun k _ ↦ h1 k
          _ = ∑ n ∈ (Finset.range K).image (fun k ↦ k + 1), μ₀ {t : 𝕜 | (0 : ℝ) ^ n < ‖t‖} :=
              (Finset.sum_image (f := fun n ↦ μ₀ {t : 𝕜 | (0 : ℝ) ^ n < ‖t‖})
                (add_left_injective 1).injOn).symm
          _ ≤ ∑' n : ℕ, μ₀ {t : 𝕜 | (0 : ℝ) ^ n < ‖t‖} :=
              CompleteLattice.summable.sum_le_tsum _ fun _ _ ↦ bot_le
      obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hC_sum hne)
      have hlt : ∑' n : ℕ, μ₀ {t : 𝕜 | (0 : ℝ) ^ n < ‖t‖} <
          (K : ℝ≥0∞) * μ₀ {t : 𝕜 | 0 < ‖t‖} :=
        (ENNReal.div_lt_iff (Or.inl hne) (Or.inl (measure_ne_top μ₀ _))).mp hK
      exact not_le_of_gt hlt (hle_K K)
    refine shiftInvariantProduct_lpSet_one_of_tsum_tail_ne_top hw.ne_zero
      (ε := fun n ↦ (1 / 2 : ℝ) ^ n) summable_geometric_two ?_
    have h0 : ∀ n : ℕ,
        μ₀ {t : 𝕜 | ‖weightProd w n‖ * (1 / 2 : ℝ) ^ n < ‖t‖} = 0 := fun n ↦ by
      have hpos_prod : 0 < ‖weightProd w n‖ * (1 / 2 : ℝ) ^ n :=
        mul_pos (norm_pos_iff.mpr (hw.weightProd_ne_zero n)) (by positivity)
      exact measure_mono_null
        (fun t (ht : ‖weightProd w n‖ * (1 / 2 : ℝ) ^ n < ‖t‖) ↦ hpos_prod.trans ht) hzero_tail
    simp_rw [h0]
    simp
  · exact Papers.arxiv_2312_13920.shiftInvariantProduct_lpSet_one_of_lt_liminf hpos hC_sum
      hw.ne_zero hlim

private lemma tsum_pow_tail_ne_top_of_log_tail {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
    {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] {α B : ℝ} (hα : 1 < α)
    (hlog : ∀ᶠ X : ℝ in atTop, (μ₀ {t : 𝕜 | X < ‖t‖}).toReal ≤ B * (Real.log X) ^ (-α))
    {C : ℝ} (hC : 1 < C) :
    ∑' n : ℕ, μ₀ {t : 𝕜 | C ^ n < ‖t‖} ≠ ∞ := by
  have hlogC_pos : 0 < Real.log C := Real.log_pos hC
  have htend : Tendsto (fun n : ℕ ↦ C ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hC
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually hlog)
  let N : ℕ := max N₀ 1
  have hsum_rpow : Summable (fun k : ℕ ↦
      B * (Real.log C) ^ (-α) * ((k + N : ℕ) : ℝ) ^ (-α)) :=
    ((summable_nat_add_iff N).mpr (Real.summable_nat_rpow.mpr (by linarith))).mul_left _
  have hsum_tail : Summable (fun k : ℕ ↦ (μ₀ {t : 𝕜 | C ^ (k + N) < ‖t‖}).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_) hsum_rpow
    have hn_ge : N₀ ≤ k + N := (le_max_left N₀ 1).trans (Nat.le_add_left N k)
    have hn_pos : 0 < ((k + N : ℕ) : ℝ) :=
      Nat.cast_pos.mpr
        (lt_of_lt_of_le zero_lt_one ((le_max_right N₀ 1).trans (Nat.le_add_left N k)))
    calc (μ₀ {t : 𝕜 | C ^ (k + N) < ‖t‖}).toReal
        ≤ B * (Real.log (C ^ (k + N))) ^ (-α) := hN₀ (k + N) hn_ge
      _ = B * (Real.log C) ^ (-α) * ((k + N : ℕ) : ℝ) ^ (-α) := by
          rw [Real.log_pow, mul_comm ((k + N : ℕ) : ℝ) (Real.log C),
            Real.mul_rpow hlogC_pos.le hn_pos.le, mul_assoc]
  have hsum_all : Summable (fun n : ℕ ↦ (μ₀ {t : 𝕜 | C ^ n < ‖t‖}).toReal) :=
    (summable_nat_add_iff N).mp hsum_tail
  have hfun : (fun n : ℕ ↦ μ₀ {t : 𝕜 | C ^ n < ‖t‖}) =
      fun n : ℕ ↦ ENNReal.ofReal (μ₀ {t : 𝕜 | C ^ n < ‖t‖}).toReal :=
    funext fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top μ₀ _)).symm
  rw [hfun, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsum_all]
  exact ENNReal.ofReal_ne_top

/-- Logarithmic tail corollary (`ℝ≥0∞` root-product form): if $\mu_0(\{t \mid X < \|t\|\}) \le
B (\log X)^{-\alpha}$ eventually as $X \to \infty$ for some $\alpha > 1$ and $B \in \mathbb{R}$,
then `shiftInvariantProduct w μ₀ (lpSet 𝕜 1) = 1` whenever
$\varliminf_{n \to \infty} \|w_0 \cdots w_{n-1}\|_{\mathrm{e}}^{1/n} > 1$. -/
theorem shiftInvariantProduct_lpSet_one_of_log_tail_enorm {𝕜 : Type*} [NormedField 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀]
    {α B : ℝ} (hα : 1 < α)
    (hlog : ∀ᶠ X : ℝ in atTop, (μ₀ {t : 𝕜 | X < ‖t‖}).toReal ≤ B * (Real.log X) ^ (-α))
    {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (hlim : 1 < liminf (fun n : ℕ ↦ ‖weightProd w n‖ₑ ^ (1 / (n : ℝ))) atTop) :
    shiftInvariantProduct w μ₀ (lpSet 𝕜 1) = 1 := by
  set L : ℝ≥0∞ := liminf (fun n : ℕ ↦ ‖weightProd w n‖ₑ ^ (1 / (n : ℝ))) atTop
  obtain ⟨C, hC1, hCL⟩ : ∃ C : ℝ, 1 < C ∧ ENNReal.ofReal C < L := by
    rcases eq_or_ne L ∞ with htop | hne
    · refine ⟨2, one_lt_two, ?_⟩
      rw [htop]
      exact ENNReal.ofReal_lt_top
    · have h1L : 1 < L.toReal := by simpa using ENNReal.toReal_strict_mono hne hlim
      have hL_pos : 0 < L.toReal := lt_trans zero_lt_one h1L
      refine ⟨(1 + L.toReal) / 2, by linarith, ?_⟩
      calc ENNReal.ofReal ((1 + L.toReal) / 2)
          < ENNReal.ofReal L.toReal := (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (by linarith)
        _ = L := ENNReal.ofReal_toReal hne
  exact shiftInvariantProduct_lpSet_one_of_lt_liminf_enorm (zero_lt_one.trans hC1)
    (tsum_pow_tail_ne_top_of_log_tail hα hlog hC1) hw hCL

/-- Logarithmic tail corollary (`ℝ` root-product form, applicable to bounded `IsWeightSeq w` such
as $w_n = 2$): if $\mu_0(\{t \mid X < \|t\|\}) \le B (\log X)^{-\alpha}$ eventually ($\alpha > 1$,
$B \in \mathbb{R}$) and $\varliminf_{n \to \infty} \|w_0 \cdots w_{n-1}\|^{1/n} > 1$ on `ℝ`, then
`shiftInvariantProduct w μ₀ (lpSet 𝕜 1) = 1`. -/
theorem shiftInvariantProduct_lpSet_one_of_log_tail {𝕜 : Type*} [NormedField 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀]
    {α B : ℝ} (hα : 1 < α)
    (hlog : ∀ᶠ X : ℝ in atTop, (μ₀ {t : 𝕜 | X < ‖t‖}).toReal ≤ B * (Real.log X) ^ (-α))
    {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (hlim : 1 < liminf (fun n : ℕ ↦ ‖weightProd w n‖ ^ (1 / (n : ℝ))) atTop) :
    shiftInvariantProduct w μ₀ (lpSet 𝕜 1) = 1 := by
  refine shiftInvariantProduct_lpSet_one_of_log_tail_enorm hα hlog hw ?_
  have h := ennrpow_liminf_gt_of_real_liminf_gt
    (f := fun n : ℕ ↦ ‖weightProd w n‖ ^ (1 / (n : ℝ))) (fun _ ↦ by positivity) zero_le_one hlim
  have hfun : (fun n : ℕ ↦ ENNReal.ofReal (‖weightProd w n‖ ^ (1 / (n : ℝ)))) =
      fun n : ℕ ↦ ‖weightProd w n‖ₑ ^ (1 / (n : ℝ)) :=
    funext fun n ↦ ofReal_norm_rpow_eq_enorm_rpow _ (by positivity)
  rwa [ENNReal.ofReal_one, hfun] at h

/-- For a sequence of nonzero scalars $w$, $\varliminf_{n \to \infty} \|w_n\|_{\mathrm{e}}^{1/n} >
1$ implies $\|w_0 \cdots w_{n-1}\|^{1/n} \to \infty$. -/
theorem tendsto_norm_weightProd_rpow_inv_atTop_of_one_lt_liminf {𝕜 : Type*} [NormedField 𝕜]
    {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (hlim : 1 < liminf (fun n : ℕ ↦ ‖w n‖ₑ ^ (1 / (n : ℝ))) atTop) :
    Tendsto (fun n : ℕ ↦ ‖weightProd w n‖ ^ (1 / (n : ℝ))) atTop atTop := by
  set L : ℝ≥0∞ := liminf (fun n : ℕ ↦ ‖w n‖ₑ ^ (1 / (n : ℝ))) atTop
  obtain ⟨ρ, hρ1, hρ_lt⟩ : ∃ ρ : ℝ, 1 < ρ ∧ ENNReal.ofReal ρ < L := by
    rcases eq_or_ne L ∞ with htop | hne
    · refine ⟨2, one_lt_two, ?_⟩
      rw [htop]
      exact ENNReal.ofReal_lt_top
    · have h1L : 1 < L.toReal := by simpa using ENNReal.toReal_strict_mono hne hlim
      have hL_pos : 0 < L.toReal := lt_trans zero_lt_one h1L
      refine ⟨(1 + L.toReal) / 2, by linarith, ?_⟩
      calc ENNReal.ofReal ((1 + L.toReal) / 2)
          < ENNReal.ofReal L.toReal := (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (by linarith)
        _ = L := ENNReal.ofReal_toReal hne
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (eventually_lt_of_lt_liminf hρ_lt (isBoundedUnder_of ⟨0, fun _ ↦ bot_le⟩))
  have hterm_ge : ∀ k : ℕ, max N₁ 1 ≤ k → ρ ^ k ≤ ‖w k‖ := fun k hk ↦ by
    have hk_pos : 0 < (k : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ((le_max_right N₁ 1).trans hk))
    have hlt_k := hN₁ k ((le_max_left N₁ 1).trans hk)
    rw [← ofReal_norm_rpow_eq_enorm_rpow _ (by positivity)] at hlt_k
    have hrpow : ρ < ‖w k‖ ^ (1 / (k : ℝ)) :=
      (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hw k)) _)).mp hlt_k
    have h1 := Real.rpow_le_rpow hρ_pos.le hrpow.le hk_pos.le
    rwa [Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      one_div_mul_cancel hk_pos.ne', Real.rpow_one] at h1
  rw [tendsto_atTop_atTop]
  intro R
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hρ1).eventually (Filter.mem_atTop (2 * max R 1)))
  let M : ℕ := max (max N₁ 1) (2 * max K 1)
  let A : ℝ := ∏ j ∈ Finset.range M, ‖w j‖
  have hA_pos : 0 < A := Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (hw j)
  have htendA : Tendsto (fun n : ℕ ↦ A ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have h0 := (Real.continuousAt_const_rpow hA_pos.ne').tendsto.comp
      tendsto_one_div_atTop_nhds_zero_nat
    rwa [Real.rpow_zero] at h0
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (htendA.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  refine ⟨max (2 * M) N₂, fun n hn ↦ ?_⟩
  have hn_ge_2M : 2 * M ≤ n := (le_max_left _ _).trans hn
  have hM_positive : 0 < M := lt_of_lt_of_le zero_lt_one
    ((le_max_right N₁ 1).trans (le_max_left _ _))
  have hM_le_n : M ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let K' : ℕ := max K 1
  have hK'_ge : 2 * max R 1 ≤ ρ ^ K' := hK K' (le_max_left K 1)
  have hIco_ge : (ρ ^ K') ^ n ≤ ∏ k ∈ Finset.Ico M n, ‖w k‖ := by
    have hcard : K' * n ≤ (2 * K') * (n - M) := by
      have h2 : n ≤ 2 * (n - M) := by omega
      nlinarith
    calc (ρ ^ K') ^ n = ρ ^ (K' * n) := (pow_mul ρ K' n).symm
      _ ≤ ρ ^ ((2 * K') * (n - M)) := pow_le_pow_right₀ hρ1.le hcard
      _ = (ρ ^ (2 * K')) ^ (n - M) := pow_mul ρ (2 * K') (n - M)
      _ = ∏ _k ∈ Finset.Ico M n, ρ ^ (2 * K') := by
          rw [Finset.prod_const, Nat.card_Ico]
      _ ≤ ∏ k ∈ Finset.Ico M n, ‖w k‖ := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
          have hk_ge_M : M ≤ k := (Finset.mem_Ico.mp hk).1
          have hk_ge_2K' : 2 * K' ≤ k := (le_max_right _ (2 * K')).trans hk_ge_M
          exact (pow_le_pow_right₀ hρ1.le hk_ge_2K').trans
            (hterm_ge k ((le_max_left (max N₁ 1) _).trans hk_ge_M))
  have hwp_ge : A * (ρ ^ K') ^ n ≤ ‖weightProd w n‖ := by
    rw [norm_weightProd, ← Finset.prod_range_mul_prod_Ico _ hM_le_n]
    exact mul_le_mul_of_nonneg_left hIco_ge hA_pos.le
  have hrpow_ge : A ^ (1 / (n : ℝ)) * ρ ^ K' ≤ ‖weightProd w n‖ ^ (1 / (n : ℝ)) := by
    calc A ^ (1 / (n : ℝ)) * ρ ^ K'
        = (A * (ρ ^ K') ^ n) ^ (1 / (n : ℝ)) := by
          rw [Real.mul_rpow hA_pos.le (by positivity), ← Real.rpow_natCast (ρ ^ K') n,
            ← Real.rpow_mul (by positivity), mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      _ ≤ ‖weightProd w n‖ ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hwp_ge (by positivity)
  have hA_half : (1 / 2 : ℝ) < A ^ (1 / (n : ℝ)) := hN₂ n ((le_max_right _ _).trans hn)
  have hR_le : R ≤ max R 1 := le_max_left R 1
  nlinarith [pow_pos hρ_pos K']

/-- Logarithmic tail corollary (`ℝ≥0∞` root-term form on nonzero scalar sequences): if
$\mu_0(\{t \mid X < \|t\|\}) \le B (\log X)^{-\alpha}$ eventually ($\alpha > 1$, $B \in
\mathbb{R}$) and $\varliminf_{n \to \infty} \|w_n\|_{\mathrm{e}}^{1/n} > 1$, then
`shiftInvariantProduct w μ₀ (lpSet 𝕜 1) = 1`. -/
theorem shiftInvariantProduct_lpSet_one_of_log_tail_term_enorm {𝕜 : Type*} [NormedField 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀]
    {α B : ℝ} (hα : 1 < α)
    (hlog : ∀ᶠ X : ℝ in atTop, (μ₀ {t : 𝕜 | X < ‖t‖}).toReal ≤ B * (Real.log X) ^ (-α))
    {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (hlim : 1 < liminf (fun n : ℕ ↦ ‖w n‖ₑ ^ (1 / (n : ℝ))) atTop) :
    shiftInvariantProduct w μ₀ (lpSet 𝕜 1) = 1 := by
  refine shiftInvariantProduct_lpSet_one_of_log_tail_enorm hα hlog hw ?_
  have htend := tendsto_norm_weightProd_rpow_inv_atTop_of_one_lt_liminf hw hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Filter.mem_atTop 2))
  have hle : (2 : ℝ≥0∞) ≤ liminf (fun n : ℕ ↦ ‖weightProd w n‖ₑ ^ (1 / (n : ℝ))) atTop := by
    refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (x := ⊤) fun _ ↦ le_top)
      (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    rw [← ofReal_norm_rpow_eq_enorm_rpow _ (by positivity), ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (hN n hn)
  exact ENNReal.one_lt_two.trans_le hle

/-- Logarithmic tail corollary (`ℝ` root-term form on nonzero scalar sequences): if
$\mu_0(\{t \mid X < \|t\|\}) \le B (\log X)^{-\alpha}$ eventually ($\alpha > 1$, $B \in
\mathbb{R}$) and $\varliminf_{n \to \infty} \|w_n\|^{1/n} > 1$ on `ℝ`, then
`shiftInvariantProduct w μ₀ (lpSet 𝕜 1) = 1`. -/
theorem shiftInvariantProduct_lpSet_one_of_log_tail_term {𝕜 : Type*} [NormedField 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀]
    {α B : ℝ} (hα : 1 < α)
    (hlog : ∀ᶠ X : ℝ in atTop, (μ₀ {t : 𝕜 | X < ‖t‖}).toReal ≤ B * (Real.log X) ^ (-α))
    {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (hlim : 1 < liminf (fun n : ℕ ↦ ‖w n‖ ^ (1 / (n : ℝ))) atTop) :
    shiftInvariantProduct w μ₀ (lpSet 𝕜 1) = 1 := by
  refine shiftInvariantProduct_lpSet_one_of_log_tail_term_enorm hα hlog hw ?_
  have h := ennrpow_liminf_gt_of_real_liminf_gt
    (f := fun n : ℕ ↦ ‖w n‖ ^ (1 / (n : ℝ))) (fun _ ↦ by positivity) zero_le_one hlim
  have hfun : (fun n : ℕ ↦ ENNReal.ofReal (‖w n‖ ^ (1 / (n : ℝ)))) =
      fun n : ℕ ↦ ‖w n‖ₑ ^ (1 / (n : ℝ)) :=
    funext fun n ↦ ofReal_norm_rpow_eq_enorm_rpow _ (by positivity)
  rwa [ENNReal.ofReal_one, hfun] at h

end SmallSubspaces

end Papers.arxiv_2312_13920
