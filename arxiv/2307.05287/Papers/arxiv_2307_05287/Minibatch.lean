module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenzheng Guo, Jing Zhao, Qiao-Li Dong, "A stochastic two-step inertial Bregman proximal
alternating linearized minimization algorithm for nonconvex and nonsmooth problems",
arXiv:2307.05287 (v1), https://arxiv.org/abs/2307.05287. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.Independence.Conditional

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation

/-!
# Cluster-Set Connectedness, Conditional Orthogonality, and Minibatch Sampling

This module formalizes the dynamical cluster-set and probabilistic minibatch tools used in
Chenzheng Guo, Jing Zhao, and Qiao-Li Dong, *"A stochastic two-step inertial Bregman proximal
alternating linearized minimization algorithm for nonconvex and nonsmooth problems"*,
`arXiv:2307.05287v1`:

1. **Ostrowski cluster-set connectedness**: connectedness of `TauCeti.omegaLimitSet` for bounded
   sequences with vanishing step sizes on proper metric spaces (for Lemma 4.3(6)).
2. **Conditional Pythagorean identity (Appendix A, Lemma A.1)**: conditional second-moment
   additivity for conditionally orthogonal and conditionally independent zero-mean Hilbert-space
   random vectors.
3. **Uniform `b`-element minibatch combinatorics without replacement**: exact inclusion/exclusion
   counts, unbiasedness, and the `(1 / (b * n))` variance bound on `Finset.powersetCard b univ`.
4. **Finite-support conditional expectation averaging bridges**: exact conditional expectation
   formulas for a random variable taking values in a `Finset` independently of a sub-`σ`-algebra
   `m`, specialized to uniform `b`-element minibatches and Bernoulli-refresh SARAH steps, plus
   discrete geometric convolution convergence (`∑_{l=1}^k r^{k-l} a_l → 0`).

## Main declarations

- `Papers.arxiv_2307_05287.isConnected_omegaLimitSet_of_isBounded_of_tendsto_dist_zero`
- `Papers.arxiv_2307_05287.condExp_norm_sum_sq_eq_of_cond_orthog`,
  `Papers.arxiv_2307_05287.condExp_inner_eq_zero_of_condIndepFun`,
  `Papers.arxiv_2307_05287.condExp_norm_sum_sq_eq_of_iCondIndepFun`
- `Papers.arxiv_2307_05287.card_powersetCard_univ_pos`,
  `Papers.arxiv_2307_05287.sum_powersetCard_ite_mem`,
  `Papers.arxiv_2307_05287.sum_powersetCard_ite_notMem`,
  `Papers.arxiv_2307_05287.avg_powersetCard_sum_eq`,
  `Papers.arxiv_2307_05287.avg_powersetCard_norm_sub_sq_le`
- `Papers.arxiv_2307_05287.condExp_finset_indep_eq_sum`,
  `Papers.arxiv_2307_05287.tendsto_geom_conv_zero`

## Source correspondence

Anchored to `arXiv:2307.05287v1`:
- Section 4, Lemma 4.3(6):
  `isConnected_omegaLimitSet_of_isBounded_of_tendsto_dist_zero`.
- Appendix A, Lemma A.1:
  `condExp_norm_sum_sq_eq_of_cond_orthog`, `condExp_inner_eq_zero_of_condIndepFun`,
  `condExp_norm_sum_sq_eq_of_iCondIndepFun`.
- Appendices A & B:
  `card_powersetCard_univ_pos`, `sum_powersetCard_ite_mem`, `sum_powersetCard_ite_notMem`,
  `avg_powersetCard_sum_eq`, `avg_powersetCard_norm_sub_sq_le`, `condExp_finset_indep_eq_sum`,
  `tendsto_geom_conv_zero`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology ProbabilityTheory

namespace Papers.arxiv_2307_05287

/-! ### 1. Ostrowski Cluster-Set Connectedness -/

section OstrowskiClusterSet

private lemma exists_crossing_nat {a : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n) (hm : a m < 0)
    (hn : 0 ≤ a n) : ∃ j ≥ m, a j < 0 ∧ 0 ≤ a (j + 1) := by
  induction n, hmn using Nat.le_induction with
  | base => exact absurd hm (not_lt.mpr hn)
  | succ k hmk ih =>
    by_cases hk : 0 ≤ a k
    · exact ih hk
    · exact ⟨k, hmk, not_le.mp hk, hn⟩

private lemma abs_infDist_sub_infDist_le {X : Type*} [PseudoMetricSpace X] (s : Set X) (p q : X) :
    |Metric.infDist p s - Metric.infDist q s| ≤ dist p q :=
  abs_sub_le_iff.mpr
    ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := p) (y := q) (s := s)],
     by rw [dist_comm]; linarith [Metric.infDist_le_infDist_add_dist (x := q) (y := p) (s := s)]⟩

/-- **Ostrowski's theorem on cluster-set connectedness**: in any proper metric space `X`, if a
sequence `z : ℕ → X` has bounded range and `dist (z (k + 1)) (z k) → 0` as `k → ∞`, then its
ω-limit set `TauCeti.omegaLimitSet z` is connected. -/
theorem isConnected_omegaLimitSet_of_isBounded_of_tendsto_dist_zero {X : Type*}
    [MetricSpace X] [ProperSpace X] {z : ℕ → X}
    (hbdd : Bornology.IsBounded (range z))
    (hstep : Tendsto (fun k ↦ dist (z (k + 1)) (z k)) atTop (𝓝 0)) :
    IsConnected (PaperLib.Optimization.omegaLimitSet z) := by
  refine ⟨PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded hbdd,
    fun U V hU hV hsub ⟨x, hxΩ, hxU⟩ ⟨y, hyΩ, hyV⟩ ↦ ?_⟩
  by_contra hdisj
  have hnot : ∀ w ∈ PaperLib.Optimization.omegaLimitSet z, w ∈ U → w ∉ V := fun w hwΩ hwU hwV ↦
    hdisj ⟨w, hwΩ, hwU, hwV⟩
  let A : Set X := PaperLib.Optimization.omegaLimitSet z ∩ U
  let B : Set X := PaperLib.Optimization.omegaLimitSet z ∩ V
  have hA_eq : A = PaperLib.Optimization.omegaLimitSet z \ V := Set.ext fun w ↦
    ⟨fun h ↦ ⟨h.1, hnot w h.1 h.2⟩, fun h ↦ ⟨h.1, (hsub h.1).resolve_right h.2⟩⟩
  have hB_eq : B = PaperLib.Optimization.omegaLimitSet z \ U := Set.ext fun w ↦
    ⟨fun h ↦ ⟨h.1, fun hwU ↦ hnot w h.1 hwU h.2⟩, fun h ↦ ⟨h.1, (hsub h.1).resolve_left h.2⟩⟩
  have hA_cl : IsClosed A := hA_eq ▸ (PaperLib.Optimization.isClosed_omegaLimitSet z).sdiff hV
  have hB_cl : IsClosed B := hB_eq ▸ (PaperLib.Optimization.isClosed_omegaLimitSet z).sdiff hU
  have hA_ne : A.Nonempty := ⟨x, hxΩ, hxU⟩
  have hB_ne : B.Nonempty := ⟨y, hyΩ, hyV⟩
  let φ : X → ℝ := fun w ↦ Metric.infDist w A - Metric.infDist w B
  have hφ_cont : Continuous φ :=
    (Metric.continuous_infDist_pt A).sub (Metric.continuous_infDist_pt B)
  have hφ_lip : ∀ p q : X, |φ p - φ q| ≤ 2 * dist p q := fun p q ↦ by
    have hsplit : φ p - φ q =
        (Metric.infDist p A - Metric.infDist q A) - (Metric.infDist p B - Metric.infDist q B) := by
      dsimp [φ]; ring
    rw [hsplit]
    exact (abs_sub _ _).trans
      (by linarith [abs_infDist_sub_infDist_le A p q, abs_infDist_sub_infDist_le B p q])
  have hφ_ne_zero : ∀ w ∈ PaperLib.Optimization.omegaLimitSet z, φ w ≠ 0 := fun w hwΩ h0 ↦ by
    have heq : Metric.infDist w A = Metric.infDist w B := sub_eq_zero.mp h0
    rcases hsub hwΩ with hwU | hwV
    · have hwA : w ∈ A := ⟨hwΩ, hwU⟩
      have hwB : w ∈ B := (hB_cl.mem_iff_infDist_zero hB_ne).mpr
        (by rw [← heq, Metric.infDist_zero_of_mem hwA])
      exact hnot w hwΩ hwU hwB.2
    · have hwB : w ∈ B := ⟨hwΩ, hwV⟩
      have hwA : w ∈ A := (hA_cl.mem_iff_infDist_zero hA_ne).mpr
        (by rw [heq, Metric.infDist_zero_of_mem hwB])
      exact hnot w hwΩ hwA.2 hwV
  have hφx_neg : φ x < 0 := by
    have hx_ne : φ x ≠ 0 := hφ_ne_zero x hxΩ
    have hx0 : Metric.infDist x A = 0 := Metric.infDist_zero_of_mem (s := A) ⟨hxΩ, hxU⟩
    have hxB_nn : 0 ≤ Metric.infDist x B := Metric.infDist_nonneg
    dsimp [φ] at hx_ne ⊢
    exact lt_of_le_of_ne (by linarith) hx_ne
  have hφy_pos : 0 < φ y := by
    have hy_ne : 0 ≠ φ y := (hφ_ne_zero y hyΩ).symm
    have hy0 : Metric.infDist y B = 0 := Metric.infDist_zero_of_mem (s := B) ⟨hyΩ, hyV⟩
    have hyA_nn : 0 ≤ Metric.infDist y A := Metric.infDist_nonneg
    dsimp [φ] at hy_ne ⊢
    exact lt_of_le_of_ne (by linarith) hy_ne
  obtain ⟨σx, hσx_mono, hσx_lim⟩ :=
    PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mp hxΩ
  obtain ⟨σy, hσy_mono, hσy_lim⟩ :=
    PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mp hyΩ
  have hex_cross : ∀ N : ℕ, ∃ j ≥ N, |φ (z j)| ≤ 2 * dist (z (j + 1)) (z j) := fun N ↦ by
    obtain ⟨Jx, hJx⟩ := eventually_atTop.mp
      ((hφ_cont.tendsto x).comp hσx_lim |>.eventually (Iio_mem_nhds hφx_neg))
    set m : ℕ := σx (max N Jx)
    have hmN : N ≤ m := (le_max_left N Jx).trans (hσx_mono.id_le _)
    have hm_neg : φ (z m) < 0 := hJx (max N Jx) (le_max_right N Jx)
    obtain ⟨Jy, hJy⟩ := eventually_atTop.mp
      ((hφ_cont.tendsto y).comp hσy_lim |>.eventually (Ioi_mem_nhds hφy_pos))
    set n : ℕ := σy (max m Jy)
    have hmn : m ≤ n := (le_max_left m Jy).trans (hσy_mono.id_le _)
    have hn_nn : 0 ≤ φ (z n) := (hJy (max m Jy) (le_max_right m Jy)).le
    obtain ⟨j, hjm, hj_neg, hj_succ⟩ :=
      exists_crossing_nat (a := fun k ↦ φ (z k)) hmn hm_neg hn_nn
    refine ⟨j, hmN.trans hjm, ?_⟩
    have habs_le : |φ (z j)| ≤ |φ (z (j + 1)) - φ (z j)| := by
      rw [abs_of_neg hj_neg, abs_of_nonneg (by linarith)]; linarith
    exact habs_le.trans (hφ_lip (z (j + 1)) (z j))
  choose next hnext_ge hnext_bound using hex_cross
  let σ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  have hσ_mono : StrictMono σ :=
    strictMono_nat_of_lt_succ fun r ↦ Nat.lt_of_succ_le (hnext_ge (σ r + 1))
  have hσ_bound : ∀ r : ℕ, |φ (z (σ r))| ≤ 2 * dist (z (σ r + 1)) (z (σ r)) := fun r ↦ by
    cases r with
    | zero => exact hnext_bound 0
    | succ r => exact hnext_bound (σ r + 1)
  obtain ⟨wStar, _, τ, hτ_mono, hw_lim⟩ :=
    hbdd.isCompact_closure.tendsto_subseq fun r ↦ subset_closure (mem_range_self (σ r))
  have hwΩ : wStar ∈ PaperLib.Optimization.omegaLimitSet z :=
    PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mpr
      ⟨σ ∘ τ, hσ_mono.comp hτ_mono, hw_lim⟩
  have hφ_lim1 : Tendsto (fun r ↦ |φ (z (σ (τ r)))|) atTop (𝓝 |φ wStar|) :=
    ((continuous_abs.comp hφ_cont).tendsto wStar).comp hw_lim
  have hφ_lim0 : Tendsto (fun r ↦ |φ (z (σ (τ r)))|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (fun r ↦ hσ_bound (τ r))
      (by simpa only [mul_zero, Function.comp_apply] using
        (hstep.comp (hσ_mono.comp hτ_mono).tendsto_atTop).const_mul 2)
  exact hφ_ne_zero wStar hwΩ (abs_eq_zero.mp (tendsto_nhds_unique hφ_lim1 hφ_lim0))

end OstrowskiClusterSet

/-! ### 2. Conditional Orthogonality and Second-Moment Additivity (Lemma A.1) -/

section CondExpOrthog

private lemma integrable_inner_of_memLp_two {Ω E : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hωf hωg
  rw [hωf, hωg]

/-- **Conditional Pythagorean / second-moment additivity** for conditionally orthogonal random
vectors: for `X : Fin t → Ω → E` in a real inner product space `E` with `MemLp (X i) 2 μ` for all
`i` and `μ[fun ω ↦ ⟪X i ω, X j ω⟫_ℝ | m] =ᵐ[μ] 0` whenever `i ≠ j`,
`μ[fun ω ↦ ‖∑ i, X i ω‖ ^ 2 | m] =ᵐ[μ] fun ω ↦ ∑ i, μ[fun ω' ↦ ‖X i ω'‖ ^ 2 | m] ω`. -/
theorem condExp_norm_sum_sq_eq_of_cond_orthog {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t : ℕ}
    {X : Fin t → Ω → E} (hX : ∀ i, MemLp (X i) 2 μ)
    (horth : ∀ i j : Fin t, i ≠ j → μ[fun ω ↦ ⟪X i ω, X j ω⟫_ℝ | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ‖∑ i : Fin t, X i ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ ∑ i : Fin t, μ[fun ω' ↦ ‖X i ω'‖ ^ 2 | m] ω := by
  have hint_pair : ∀ i j : Fin t, Integrable (fun ω ↦ ⟪X i ω, X j ω⟫_ℝ) μ :=
    fun i j ↦ integrable_inner_of_memLp_two (hX i) (hX j)
  have hint_row : ∀ i : Fin t, Integrable (∑ j : Fin t, fun ω ↦ ⟪X i ω, X j ω⟫_ℝ) μ :=
    fun i ↦ integrable_finsetSum' _ fun j _ ↦ hint_pair i j
  have hexpand : (fun ω ↦ ‖∑ i : Fin t, X i ω‖ ^ 2) =
      ∑ i : Fin t, ∑ j : Fin t, fun ω ↦ ⟪X i ω, X j ω⟫_ℝ := by
    ext ω; rw [← real_inner_self_eq_norm_sq, sum_inner]; simp only [Finset.sum_apply, inner_sum]
  have hsum1 := condExp_finsetSum (s := (Finset.univ : Finset (Fin t)))
    (f := fun i ↦ ∑ j : Fin t, fun ω ↦ ⟪X i ω, X j ω⟫_ℝ) (fun i _ ↦ hint_row i) m
  have hae_row : ∀ᵐ ω ∂μ, ∀ i : Fin t,
      μ[∑ j : Fin t, (fun ω' ↦ ⟪X i ω', X j ω'⟫_ℝ) | m] ω =
        (∑ j : Fin t, μ[fun ω' ↦ ⟪X i ω', X j ω'⟫_ℝ | m]) ω :=
    ae_all_iff.mpr fun i ↦ condExp_finsetSum (fun j _ ↦ hint_pair i j) m
  have hae_orth : ∀ᵐ ω ∂μ, ∀ i j : Fin t, i ≠ j →
      μ[fun ω' ↦ ⟪X i ω', X j ω'⟫_ℝ | m] ω = 0 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      if hij : i = j then Eventually.of_forall fun _ hne ↦ absurd hij hne
      else (horth i j hij).mono fun _ hω _ ↦ hω
  rw [hexpand]
  filter_upwards [hsum1, hae_row, hae_orth] with ω h1 hrow horth_ω
  rw [h1, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hrow i, Finset.sum_apply, Finset.sum_eq_single i]
  · simp only [real_inner_self_eq_norm_sq]
  · exact fun j _ hji ↦ horth_ω i j hji.symm
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- If `X` and `Y` are conditionally independent given `m` on a standard Borel space `(Ω, m₀, μ)`
with finite measure `μ` and take values in a separable real Hilbert space `E`, `MemLp X 2 μ`,
`MemLp Y 2 μ`, and `μ[X | m] =ᵐ[μ] 0`, then `μ[fun ω ↦ ⟪X ω, Y ω⟫_ℝ | m] =ᵐ[μ] 0`. -/
theorem condExp_inner_eq_zero_of_condIndepFun {Ω E : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ m₀) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X Y : Ω → E} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_lp : MemLp X 2 μ) (hY_lp : MemLp Y 2 μ)
    (hindep : ProbabilityTheory.CondIndepFun m hm X Y μ)
    (hmean : μ[X | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ⟪X ω, Y ω⟫_ℝ | m] =ᵐ[μ] 0 := by
  let κ := ProbabilityTheory.condExpKernel μ m
  have hprod_trim :=
    (ProbabilityTheory.condIndepFun_iff_map_prod_eq_prod_map_map hX_meas hY_meas).mp hindep
  have hprod : ∀ᵐ ω ∂μ,
      (κ ω).map (fun y ↦ (X y, Y y)) = ((κ ω).map X).prod ((κ ω).map Y) := by
    filter_upwards [ae_eq_of_ae_eq_trim hprod_trim] with ω hω
    change (κ.map (fun y ↦ (X y, Y y))) ω = (κ.map X ×ₖ κ.map Y) ω at hω
    rwa [ProbabilityTheory.Kernel.map_apply _ (hX_meas.prodMk hY_meas),
      ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.map_apply _ hX_meas,
      ProbabilityTheory.Kernel.map_apply _ hY_meas] at hω
  have hX_int : Integrable X μ := hX_lp.integrable one_le_two
  have hY_int : Integrable Y μ := hY_lp.integrable one_le_two
  have hXY_int : Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) μ := integrable_inner_of_memLp_two hX_lp hY_lp
  filter_upwards [hprod, hX_int.condExpKernel_ae, hY_int.condExpKernel_ae,
    ProbabilityTheory.condExp_ae_eq_integral_condExpKernel hm hXY_int,
    ProbabilityTheory.condExp_ae_eq_integral_condExpKernel hm hX_int, hmean] with
    ω hω_prod hωX hωY hω_XY hω_X hω_0
  change μ[fun y ↦ ⟪X y, Y y⟫_ℝ | m] ω = 0
  rw [hω_XY]
  have hint_id_X : Integrable (id : E → E) ((κ ω).map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX_meas.aemeasurable).mpr hωX
  have hint_id_Y : Integrable (id : E → E) ((κ ω).map Y) :=
    (integrable_map_measure aestronglyMeasurable_id hY_meas.aemeasurable).mpr hωY
  have hbilin_asm :
      AEStronglyMeasurable (fun z : E × E ↦ (innerSL ℝ) z.1 z.2)
        ((κ ω).map (fun y ↦ (X y, Y y))) := by
    rw [hω_prod]
    exact Continuous.comp_aestronglyMeasurable₂ (g := fun a b : E ↦ (innerSL ℝ) a b)
      (by fun_prop) aestronglyMeasurable_id.comp_fst aestronglyMeasurable_id.comp_snd
  have hmap_eq : ∫ y, ⟪X y, Y y⟫_ℝ ∂(κ ω) =
      ∫ z : E × E, (innerSL ℝ) z.1 z.2 ∂((κ ω).map (fun y ↦ (X y, Y y))) :=
    (integral_map (hX_meas.prodMk hY_meas).aemeasurable hbilin_asm).symm
  have hprod_int := integral_prod_bilin (innerSL ℝ) hint_id_X hint_id_Y
  dsimp only [id_eq] at hprod_int
  have hmap_X : ∫ x : E, x ∂((κ ω).map X) = ∫ y, X y ∂(κ ω) :=
    integral_map hX_meas.aemeasurable aestronglyMeasurable_id
  have hX0 : ∫ y, X y ∂(κ ω) = 0 := by
    have h0 : μ[X | m] ω = 0 := hω_0
    rwa [← hω_X]
  rw [hmap_eq, hω_prod, hprod_int, hmap_X, hX0]
  simp

/-- **Conditional second-moment additivity for conditionally independent zero-mean random
vectors**: if `X : Fin t → Ω → E` in a separable real Hilbert space `E` is conditionally
independent given `m` (`iCondIndepFun m hm X μ`), each `X i` is measurable with `MemLp (X i) 2 μ`,
and `μ[X i | m] =ᵐ[μ] 0`, then
`μ[fun ω ↦ ‖∑ i, X i ω‖ ^ 2 | m] =ᵐ[μ] fun ω ↦ ∑ i, μ[fun ω' ↦ ‖X i ω'‖ ^ 2 | m] ω`. -/
theorem condExp_norm_sum_sq_eq_of_iCondIndepFun {Ω E : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ m₀) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {t : ℕ}
    {X : Fin t → Ω → E} (hmeas : ∀ i, Measurable (X i)) (hX : ∀ i, MemLp (X i) 2 μ)
    (hindep : ProbabilityTheory.iCondIndepFun m hm X μ)
    (hmean : ∀ i, μ[X i | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ‖∑ i : Fin t, X i ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ ∑ i : Fin t, μ[fun ω' ↦ ‖X i ω'‖ ^ 2 | m] ω :=
  condExp_norm_sum_sq_eq_of_cond_orthog hX fun i j hij ↦
    condExp_inner_eq_zero_of_condIndepFun hm (hmeas i) (hmeas j) (hX i) (hX j)
      (hindep.condIndepFun hij) (hmean i)

end CondExpOrthog

/-! ### 3. Uniform Minibatch Sampling Without Replacement -/

section MinibatchCombinatorics

private lemma filter_univ_mem_eq {n : ℕ} (B : Finset (Fin n)) :
    (Finset.univ : Finset (Fin n)).filter (· ∈ B) = B := by ext x; simp

private lemma card_filter_mem_powersetCard_eq {b n : ℕ} (j k : Fin n) :
    ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).filter (j ∈ ·)).card =
      ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).filter (k ∈ ·)).card := by
  let e := (Equiv.swap j k).toEmbedding
  refine Finset.card_bij (fun B _ ↦ B.map e) ?_ (fun _ _ _ _ h ↦ Finset.map_injective e h) ?_
  · intro B hB
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hB.1.2]⟩,
      Finset.mem_map.mpr ⟨j, hB.2, Equiv.swap_apply_left j k⟩⟩
  · intro B hB
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hB
    refine ⟨B.map e, ?_, by ext x; simp [e]⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hB.1.2]⟩,
      Finset.mem_map.mpr ⟨k, hB.2, Equiv.swap_apply_right j k⟩⟩

private lemma mul_card_filter_mem_powersetCard (b n : ℕ) (j : Fin n) :
    n * ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).filter (j ∈ ·)).card =
      (Finset.powersetCard b (Finset.univ : Finset (Fin n))).card * b := by
  let S := Finset.powersetCard b (Finset.univ : Finset (Fin n))
  calc n * (S.filter (j ∈ ·)).card
      = ∑ _k : Fin n, (S.filter (j ∈ ·)).card := by simp
    _ = ∑ k : Fin n, (S.filter (k ∈ ·)).card :=
        Finset.sum_congr rfl fun k _ ↦ card_filter_mem_powersetCard_eq j k
    _ = ∑ k : Fin n, ∑ B ∈ S, if k ∈ B then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
    _ = ∑ B ∈ S, ∑ k : Fin n, if k ∈ B then 1 else 0 := Finset.sum_comm
    _ = ∑ B ∈ S, B.card := Finset.sum_congr rfl fun _ _ ↦ by simp
    _ = ∑ _B ∈ S, b := Finset.sum_congr rfl fun _ hB ↦ (Finset.mem_powersetCard.mp hB).2
    _ = S.card * b := by simp

private lemma card_filter_mem_powersetCard_real (b n : ℕ) (j : Fin n) :
    (((Finset.powersetCard b (Finset.univ : Finset (Fin n))).filter (j ∈ ·)).card : ℝ) =
      ((b : ℝ) / n) * ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).card : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr j.pos
  have hnat : ((n *
      ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).filter (j ∈ ·)).card : ℕ) : ℝ) =
      (((Finset.powersetCard b (Finset.univ : Finset (Fin n))).card * b : ℕ) : ℝ) := by
    exact_mod_cast mul_card_filter_mem_powersetCard b n j
  push_cast at hnat
  field_simp [hn_pos.ne']
  linarith

/-- For `b ≤ n`, the family `Finset.powersetCard b (Finset.univ : Finset (Fin n))` of `b`-element
minibatches in `Fin n` has strictly positive cardinality. -/
theorem card_powersetCard_univ_pos {b n : ℕ} (hbn : b ≤ n) :
    0 < (Finset.powersetCard b (Finset.univ : Finset (Fin n))).card := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact Nat.choose_pos hbn

/-- Exact single-index inclusion sum over all `b`-element subsets of `Fin n`:
`∑ B ∈ powersetCard b univ, (if j ∈ B then a else 0) = (b / n) * (powersetCard b univ).card * a`. -/
theorem sum_powersetCard_ite_mem {b n : ℕ} (j : Fin n) (a : ℝ) :
    (∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)), if j ∈ B then a else 0) =
      ((b : ℝ) / n) * ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).card : ℝ) * a := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_mem_powersetCard_real]

/-- Exact single-index exclusion sum over all `b`-element subsets of `Fin n`:
`∑ B ∈ powersetCard b univ, (if j ∉ B then a else 0) =
  (1 - b / n) * (powersetCard b univ).card * a`. -/
theorem sum_powersetCard_ite_notMem {b n : ℕ} (j : Fin n) (a : ℝ) :
    (∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)), if j ∉ B then a else 0) =
      (1 - (b : ℝ) / n) *
        ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).card : ℝ) * a := by
  let S := Finset.powersetCard b (Finset.univ : Finset (Fin n))
  have htot : (∑ B ∈ S, if j ∈ B then a else 0) + (∑ B ∈ S, if j ∉ B then a else 0) =
      (S.card : ℝ) * a := by
    rw [← Finset.sum_add_distrib,
      show (∑ B ∈ S, ((if j ∈ B then a else 0) + (if j ∉ B then a else 0))) = ∑ _B ∈ S, a from
        Finset.sum_congr rfl fun B _ ↦ by by_cases hj : j ∈ B <;> simp [hj],
      Finset.sum_const, nsmul_eq_mul]
  have hmem := sum_powersetCard_ite_mem (b := b) j a
  change (∑ B ∈ S, if j ∉ B then a else 0) = (1 - (b : ℝ) / n) * (S.card : ℝ) * a
  change (∑ B ∈ S, if j ∈ B then a else 0) = ((b : ℝ) / n) * (S.card : ℝ) * a at hmem
  linarith

/-- **Unbiasedness of uniform `b`-subset minibatch averages** (`1 ≤ b ≤ n`): in any real module
`E`, averaging `b⁻¹ • ∑ i ∈ B, v i` uniformly over `B ∈ powersetCard b univ` recovers the full
average `n⁻¹ • ∑ j : Fin n, v j`. -/
theorem avg_powersetCard_sum_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {b n : ℕ}
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (v : Fin n → E) :
    (((Finset.powersetCard b (Finset.univ : Finset (Fin n))).card : ℝ)⁻¹ •
      ∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)), ((b : ℝ)⁻¹ • ∑ i ∈ B, v i)) =
      (n : ℝ)⁻¹ • ∑ j : Fin n, v j := by
  let S := Finset.powersetCard b (Finset.univ : Finset (Fin n))
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_powersetCard_univ_pos hbn)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hswap : ∑ B ∈ S, ∑ i ∈ B, v i = ∑ j : Fin n, (((b : ℝ) / n) * (S.card : ℝ)) • v j := by
    calc ∑ B ∈ S, ∑ i ∈ B, v i
        = ∑ B ∈ S, ∑ j : Fin n, if j ∈ B then v j else 0 := Finset.sum_congr rfl fun B _ ↦ by
            rw [← Finset.sum_filter, filter_univ_mem_eq]
      _ = ∑ j : Fin n, ∑ B ∈ S, if j ∈ B then v j else 0 := Finset.sum_comm
      _ = ∑ j : Fin n, (((b : ℝ) / n) * (S.card : ℝ)) • v j := Finset.sum_congr rfl fun j _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
              card_filter_mem_powersetCard_real]
  change (S.card : ℝ)⁻¹ • ∑ B ∈ S, ((b : ℝ)⁻¹ • ∑ i ∈ B, v i) = (n : ℝ)⁻¹ • ∑ j : Fin n, v j
  rw [← Finset.smul_sum, hswap, ← Finset.smul_sum, smul_smul, smul_smul]
  congr 1
  field_simp [hS_pos.ne', hb_pos.ne']

private lemma exists_perm_map_pair {n : ℕ} {i k i' k' : Fin n} (hik : i ≠ k) (hik' : i' ≠ k') :
    ∃ σ : Equiv.Perm (Fin n), σ i = i' ∧ σ k = k' := by
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i i'
  have hσ₁_i : σ₁ i = i' := Equiv.swap_apply_left i i'
  have hσ₁_k_ne : σ₁ k ≠ i' := fun h ↦ hik (σ₁.injective (hσ₁_i.trans h.symm))
  refine ⟨σ₁.trans (Equiv.swap (σ₁ k) k'), ?_, Equiv.swap_apply_left (σ₁ k) k'⟩
  change Equiv.swap (σ₁ k) k' (σ₁ i) = i'
  rw [hσ₁_i]
  exact Equiv.swap_apply_of_ne_of_ne hσ₁_k_ne.symm hik'

private lemma card_filter_mem_and_mem_powersetCard_eq {b n : ℕ} {i k i' k' : Fin n}
    (hik : i ≠ k) (hik' : i' ≠ k') :
    ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).filter
      (fun B ↦ i ∈ B ∧ k ∈ B)).card =
    ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).filter
      (fun B ↦ i' ∈ B ∧ k' ∈ B)).card := by
  obtain ⟨σ, hσi, hσk⟩ := exists_perm_map_pair hik hik'
  refine Finset.card_bij (fun B _ ↦ B.map σ.toEmbedding) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective σ.toEmbedding h) ?_
  · intro B hB
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hB.1.2]⟩,
      Finset.mem_map.mpr ⟨i, hB.2.1, hσi⟩, Finset.mem_map.mpr ⟨k, hB.2.2, hσk⟩⟩
  · intro B hB
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hB
    refine ⟨B.map σ.symm.toEmbedding, ?_, by ext x; simp⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hB.1.2]⟩,
      Finset.mem_map.mpr ⟨i', hB.2.1, σ.symm_apply_eq.mpr hσi.symm⟩,
      Finset.mem_map.mpr ⟨k', hB.2.2, σ.symm_apply_eq.mpr hσk.symm⟩⟩

private lemma mul_card_filter_mem_and_mem_powersetCard {b n : ℕ} {i k : Fin n} (hik : i ≠ k) :
    (n * (n - 1)) *
      ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).filter
        (fun B ↦ i ∈ B ∧ k ∈ B)).card =
      (Finset.powersetCard b (Finset.univ : Finset (Fin n))).card * (b * (b - 1)) := by
  let S := Finset.powersetCard b (Finset.univ : Finset (Fin n))
  let c := (S.filter (fun B ↦ i ∈ B ∧ k ∈ B)).card
  have hlhs : (n * (n - 1)) * c =
      ∑ i' : Fin n, ∑ k' ∈ Finset.univ.erase i',
        (S.filter (fun B ↦ i' ∈ B ∧ k' ∈ B)).card := by
    have hcongr : ∑ i' : Fin n, ∑ k' ∈ Finset.univ.erase i',
        (S.filter (fun B ↦ i' ∈ B ∧ k' ∈ B)).card = ∑ _i' : Fin n, (n - 1) * c := by
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [show (∑ k' ∈ Finset.univ.erase i', (S.filter (fun B ↦ i' ∈ B ∧ k' ∈ B)).card) =
          ∑ _k' ∈ Finset.univ.erase i', c from Finset.sum_congr rfl fun k' hk' ↦
            (card_filter_mem_and_mem_powersetCard_eq hik (Finset.ne_of_mem_erase hk').symm).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i'),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  have hrhs : ∑ i' : Fin n, ∑ k' ∈ Finset.univ.erase i',
      (S.filter (fun B ↦ i' ∈ B ∧ k' ∈ B)).card = S.card * (b * (b - 1)) := by
    calc ∑ i' : Fin n, ∑ k' ∈ Finset.univ.erase i', (S.filter (fun B ↦ i' ∈ B ∧ k' ∈ B)).card
        = ∑ i' : Fin n, ∑ k' ∈ Finset.univ.erase i',
            ∑ B ∈ S, if i' ∈ B ∧ k' ∈ B then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
      _ = ∑ i' : Fin n, ∑ B ∈ S, ∑ k' ∈ Finset.univ.erase i',
            if i' ∈ B ∧ k' ∈ B then 1 else 0 := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ B ∈ S, ∑ i' : Fin n, ∑ k' ∈ Finset.univ.erase i',
            if i' ∈ B ∧ k' ∈ B then 1 else 0 := Finset.sum_comm
      _ = ∑ _B ∈ S, b * (b - 1) := by
          refine Finset.sum_congr rfl fun B hB ↦ ?_
          have hB_card : B.card = b := (Finset.mem_powersetCard.mp hB).2
          have hrow : ∀ i' : Fin n,
              (∑ k' ∈ Finset.univ.erase i', if i' ∈ B ∧ k' ∈ B then 1 else 0) =
                if i' ∈ B then b - 1 else 0 := fun i' ↦ by
            by_cases hi' : i' ∈ B
            · simp only [hi', true_and, ↓reduceIte, ← Finset.card_filter]
              have hfilt : (Finset.univ.erase i').filter (· ∈ B) = B.erase i' := by
                ext k'; simp [and_comm]
              rw [hfilt, Finset.card_erase_of_mem hi', hB_card]
            · simp [hi']
          simp_rw [hrow, ← Finset.sum_filter, filter_univ_mem_eq, Finset.sum_const, hB_card,
            smul_eq_mul]
      _ = S.card * (b * (b - 1)) := by simp
  exact hlhs.trans hrhs

/-- **Variance bound for uniform `b`-element minibatch averages without replacement** (`1 ≤ b ≤ n`):
in any real inner product space `E`, the uniform average over `B ∈ powersetCard b univ` of
`‖b⁻¹ • ∑ i ∈ B, v i - n⁻¹ • ∑ j : Fin n, v j‖ ^ 2` is at most `(1 / (b * n)) * ∑ j, ‖v j‖ ^ 2`. -/
theorem avg_powersetCard_norm_sub_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b n : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (v : Fin n → E) :
    ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).card : ℝ)⁻¹ *
      ∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)),
        ‖(b : ℝ)⁻¹ • (∑ i ∈ B, v i) - (n : ℝ)⁻¹ • (∑ j : Fin n, v j)‖ ^ 2 ≤
      (1 / ((b : ℝ) * n)) * ∑ j : Fin n, ‖v j‖ ^ 2 := by
  let S := Finset.powersetCard b (Finset.univ : Finset (Fin n))
  have hn1 : 1 ≤ n := hb1.trans hbn
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_powersetCard_univ_pos hbn)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let vBar : E := (n : ℝ)⁻¹ • ∑ j : Fin n, v j
  let w : Fin n → E := fun j ↦ v j - vBar
  have hw_sum : ∑ j : Fin n, w j = 0 := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, vBar, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, sub_self]
  have hw_norm_le : ∑ j : Fin n, ‖w j‖ ^ 2 ≤ ∑ j : Fin n, ‖v j‖ ^ 2 := by
    have hexp : ∑ j : Fin n, ‖w j‖ ^ 2 =
        (∑ j : Fin n, ‖v j‖ ^ 2) - 2 * ⟪∑ j : Fin n, v j, vBar⟫_ℝ + (n : ℝ) * ‖vBar‖ ^ 2 := by
      have hterm : ∀ j : Fin n, ‖w j‖ ^ 2 = ‖v j‖ ^ 2 - 2 * ⟪v j, vBar⟫_ℝ + ‖vBar‖ ^ 2 :=
        fun j ↦ norm_sub_sq_real (v j) vBar
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← sum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_v : ∑ j : Fin n, v j = (n : ℝ) • vBar := by
      simp [vBar, smul_smul, mul_inv_cancel₀ hn_pos.ne']
    rw [hexp, hsum_v, real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖vBar‖]
  have hB_diff : ∀ B ∈ S, (b : ℝ)⁻¹ • (∑ i ∈ B, v i) - vBar = (b : ℝ)⁻¹ • ∑ i ∈ B, w i := by
    intro B hB
    have hB_card : B.card = b := (Finset.mem_powersetCard.mp hB).2
    have hsub : ∑ i ∈ B, w i = (∑ i ∈ B, v i) - (b : ℝ) • vBar := by
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, hB_card, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hsub, smul_sub, smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]
  by_cases hn_lt2 : n < 2
  · have hn_eq1 : n = 1 := by omega
    subst hn_eq1
    have hb_eq1 : b = 1 := by omega
    subst hb_eq1
    have hw0 : ∀ i : Fin 1, w i = 0 := fun i ↦ by fin_cases i; simpa using hw_sum
    have hzero : ∑ B ∈ S, ‖(1 : ℝ)⁻¹ • (∑ i ∈ B, v i) - vBar‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun B hB ↦ by
        have hb1' := hB_diff B hB
        simp only [Nat.cast_one] at hb1'
        rw [hb1', Finset.sum_eq_zero fun i _ ↦ hw0 i]; simp
    change (S.card : ℝ)⁻¹ * ∑ B ∈ S, ‖((1 : ℕ) : ℝ)⁻¹ • (∑ i ∈ B, v i) - vBar‖ ^ 2 ≤ _
    simp only [Nat.cast_one] at hzero ⊢
    rw [hzero, mul_zero]; positivity
  · have hn2 : 2 ≤ n := not_lt.mp hn_lt2
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hpair_real : ∀ {i k : Fin n}, i ≠ k →
        (((S.filter (fun B ↦ i ∈ B ∧ k ∈ B)).card : ℝ)) =
          (((b : ℝ) * ((b : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) * (S.card : ℝ) := by
      intro i k hik
      have hnat : (((n * (n - 1)) * (S.filter (fun B ↦ i ∈ B ∧ k ∈ B)).card : ℕ) : ℝ) =
          ((S.card * (b * (b - 1)) : ℕ) : ℝ) := by
        exact_mod_cast mul_card_filter_mem_and_mem_powersetCard (b := b) hik
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hb1, Nat.cast_one] at hnat
      field_simp [hn_pos.ne', hn1_pos.ne']
      linarith
    have hnorm_B : ∀ B ∈ S,
        ‖(b : ℝ)⁻¹ • (∑ i ∈ B, v i) - vBar‖ ^ 2 =
          (b : ℝ)⁻¹ ^ 2 *
            ((∑ i ∈ B, ‖w i‖ ^ 2) + ∑ i ∈ B, ∑ k ∈ B.erase i, ⟪w i, w k⟫_ℝ) := fun B hB ↦ by
      rw [hB_diff B hB, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), mul_pow]
      congr 1
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have hsplit : ∀ i ∈ B, ⟪w i, ∑ k ∈ B, w k⟫_ℝ =
          ‖w i‖ ^ 2 + ∑ k ∈ B.erase i, ⟪w i, w k⟫_ℝ := fun i hi ↦ by
        conv_lhs => rw [inner_sum, ← Finset.insert_erase hi,
          Finset.sum_insert (Finset.notMem_erase i B), real_inner_self_eq_norm_sq]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hdiag : ∑ B ∈ S, ∑ i ∈ B, ‖w i‖ ^ 2 =
        ((b : ℝ) / n) * (S.card : ℝ) * ∑ i : Fin n, ‖w i‖ ^ 2 := by
      calc ∑ B ∈ S, ∑ i ∈ B, ‖w i‖ ^ 2
          = ∑ B ∈ S, ∑ i : Fin n, if i ∈ B then ‖w i‖ ^ 2 else 0 := Finset.sum_congr rfl fun B _ ↦
              by rw [← Finset.sum_filter, filter_univ_mem_eq]
        _ = ∑ i : Fin n, ∑ B ∈ S, if i ∈ B then ‖w i‖ ^ 2 else 0 := Finset.sum_comm
        _ = ∑ i : Fin n, ((b : ℝ) / n) * (S.card : ℝ) * ‖w i‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ sum_powersetCard_ite_mem i (‖w i‖ ^ 2)
        _ = ((b : ℝ) / n) * (S.card : ℝ) * ∑ i : Fin n, ‖w i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    have hoff : ∑ B ∈ S, ∑ i ∈ B, ∑ k ∈ B.erase i, ⟪w i, w k⟫_ℝ =
        -((((b : ℝ) * ((b : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) * (S.card : ℝ) *
          ∑ i : Fin n, ‖w i‖ ^ 2) := by
      have h1 : ∀ B ∈ S, ∑ i ∈ B, ∑ k ∈ B.erase i, ⟪w i, w k⟫_ℝ =
          ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, if i ∈ B ∧ k ∈ B then ⟪w i, w k⟫_ℝ else 0 := by
        intro B _
        have houter : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
            (if i ∈ B ∧ k ∈ B then ⟪w i, w k⟫_ℝ else 0) =
            ∑ i : Fin n, if i ∈ B then ∑ k ∈ B.erase i, ⟪w i, w k⟫_ℝ else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : i ∈ B
            · simp only [hi, true_and, ↓reduceIte, ← Finset.sum_filter]
              have hfilt : (Finset.univ.erase i).filter (· ∈ B) = B.erase i := by
                ext k; simp [and_comm]
              rw [hfilt]
            · simp [hi]
        rw [houter, ← Finset.sum_filter, filter_univ_mem_eq]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∑ i : Fin n, ∑ B ∈ S, ∑ k ∈ Finset.univ.erase i,
          (if i ∈ B ∧ k ∈ B then ⟪w i, w k⟫_ℝ else 0) =
          ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
            ((((b : ℝ) * ((b : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) * (S.card : ℝ)) *
              ⟪w i, w k⟫_ℝ := Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            hpair_real (Finset.ne_of_mem_erase hk).symm]
      have h3 : ∀ i : Fin n, ∑ k ∈ Finset.univ.erase i, ⟪w i, w k⟫_ℝ = -‖w i‖ ^ 2 := fun i ↦ by
        have herase : ∑ k ∈ Finset.univ.erase i, w k = -w i :=
          eq_neg_of_add_eq_zero_right
            (by rw [Finset.add_sum_erase Finset.univ w (Finset.mem_univ i), hw_sum])
        rw [← inner_sum, herase, inner_neg_right, real_inner_self_eq_norm_sq]
      rw [h2]
      simp_rw [← Finset.mul_sum, h3, Finset.sum_neg_distrib, mul_neg]
    have htotal : (S.card : ℝ)⁻¹ * ∑ B ∈ S, ‖(b : ℝ)⁻¹ • (∑ i ∈ B, v i) - vBar‖ ^ 2 =
        (((n : ℝ) - b) / ((b : ℝ) * n * ((n : ℝ) - 1))) * ∑ i : Fin n, ‖w i‖ ^ 2 := by
      rw [Finset.sum_congr rfl hnorm_B, ← Finset.mul_sum, Finset.sum_add_distrib, hdiag, hoff]
      field_simp [hS_pos.ne', hb_pos.ne', hn_pos.ne', hn1_pos.ne']
      ring
    change (S.card : ℝ)⁻¹ * ∑ B ∈ S, ‖(b : ℝ)⁻¹ • (∑ i ∈ B, v i) - vBar‖ ^ 2 ≤ _
    rw [htotal]
    have hcoef_le : ((n : ℝ) - b) / ((b : ℝ) * n * ((n : ℝ) - 1)) ≤ 1 / ((b : ℝ) * n) := by
      have hb1_real : (1 : ℝ) ≤ b := by exact_mod_cast hb1
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        show (b : ℝ) * n * ((n : ℝ) - 1) = ((n : ℝ) - 1) * ((b : ℝ) * n) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (((n : ℝ) - b) / ((b : ℝ) * n * ((n : ℝ) - 1))) * ∑ i : Fin n, ‖w i‖ ^ 2
        ≤ (1 / ((b : ℝ) * n)) * ∑ i : Fin n, ‖w i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ (1 / ((b : ℝ) * n)) * ∑ i : Fin n, ‖v i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hw_norm_le (by positivity)

end MinibatchCombinatorics

/-! ### 4. Finite-Support Conditional Expectation Averaging and Geometric Convolution -/

section FiniteSupportCondExp

/-- **Finite-support conditional expectation averaging**: if a random variable `I : Ω → α` takes
values in a `Finset S` almost everywhere, and for every `a ∈ S` the event `{ω | I ω = a}` is
independent of the sub-`σ`-algebra `m` (with `μ.real {ω | I ω = a} = w a`), then for any family
`g : α → Ω → ℝ` of `m`-strongly measurable integrable functions,
`μ[fun ω ↦ g (I ω) ω | m] =ᵐ[μ] fun ω ↦ ∑ a ∈ S, w a * g a ω`. -/
theorem condExp_finset_indep_eq_sum {Ω α : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Finset α} {I : Ω → α} {w : α → ℝ} {g : α → Ω → ℝ}
    (hI_mem : ∀ᵐ ω ∂μ, I ω ∈ S)
    (hI_meas : ∀ a ∈ S, MeasurableSet[m₀] {ω | I ω = a})
    (hI_indep : ∀ a ∈ S, ∀ A, MeasurableSet[m] A →
      μ (A ∩ {ω | I ω = a}) = μ A * μ {ω | I ω = a})
    (hI_prob : ∀ a ∈ S, μ.real {ω | I ω = a} = w a)
    (hg_sm : ∀ a ∈ S, StronglyMeasurable[m] (g a))
    (hg_int : ∀ a ∈ S, Integrable (g a) μ) :
    μ[fun ω ↦ g (I ω) ω | m] =ᵐ[μ] fun ω ↦ ∑ a ∈ S, w a * g a ω := by
  classical
  have hterm_int : ∀ a ∈ S, Integrable (fun ω ↦ ({ω' | I ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω) *
      g a ω) μ := fun a ha ↦ by
    refine (hg_int a ha).mono
      (((stronglyMeasurable_const.indicator (hI_meas a ha)).mul
        ((hg_sm a ha).mono hm)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : I ω = a <;> simp [hω]
  have hdecomp : (fun ω ↦ g (I ω) ω) =ᵐ[μ]
      ∑ a ∈ S, fun ω ↦ ({ω' | I ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω) * g a ω := by
    filter_upwards [hI_mem] with ω hω
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (I ω)]
    · simp
    · intro a _ hne; simp [Set.indicator_of_notMem, hne.symm]
    · intro hnot; exact absurd hω hnot
  have hterm_ce : ∀ a ∈ S,
      μ[fun ω ↦ ({ω' | I ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω) * g a ω | m] =ᵐ[μ]
        fun ω ↦ w a * g a ω := fun a ha ↦ by
    have hsm_ga : StronglyMeasurable[m] (g a) := hg_sm a ha
    have hind_int : Integrable ({ω' | I ω' = a}.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator (hI_meas a ha)
    have hce_ind : μ[{ω' | I ω' = a}.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ] fun _ ↦ w a := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hm hind_int
        (fun s _ _ ↦ integrableOn_const) (fun s hs _ ↦ ?_)
        stronglyMeasurable_const.aestronglyMeasurable).symm
      rw [setIntegral_const, setIntegral_indicator (hI_meas a ha), setIntegral_const,
        smul_eq_mul, smul_eq_mul, mul_one, ← hI_prob a ha, Measure.real_def, Measure.real_def,
        Measure.real_def, hI_indep a ha s hs, ENNReal.toReal_mul]
    have hmul := condExp_mul_of_stronglyMeasurable_right hsm_ga (hterm_int a ha) hind_int
    filter_upwards [hmul, hce_ind] with ω hω1 hω2
    have hω1' : μ[fun ω' ↦ ({ω'' | I ω'' = a}.indicator (fun _ ↦ (1 : ℝ)) ω') * g a ω' | m] ω =
        μ[{ω'' | I ω'' = a}.indicator (fun _ ↦ (1 : ℝ)) | m] ω * g a ω := hω1
    rw [hω1', hω2]
  have hsum_ce := condExp_finsetSum (s := S)
    (f := fun a ω ↦ ({ω' | I ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω) * g a ω) hterm_int m
  have hae_all : ∀ᵐ ω ∂μ, ∀ a ∈ S,
      μ[fun ω' ↦ ({ω'' | I ω'' = a}.indicator (fun _ ↦ (1 : ℝ)) ω') * g a ω' | m] ω =
        w a * g a ω := by
    have hlist : ∀ᵐ ω ∂μ, ∀ a : S,
        μ[fun ω' ↦ ({ω'' | I ω'' = a.1}.indicator (fun _ ↦ (1 : ℝ)) ω') * g a.1 ω' | m] ω =
          w a.1 * g a.1 ω :=
      ae_all_iff.mpr fun a ↦ hterm_ce a.1 a.2
    filter_upwards [hlist] with ω hω a ha
    exact hω ⟨a, ha⟩
  filter_upwards [condExp_congr_ae hdecomp, hsum_ce, hae_all] with ω h1 h2 h3
  rw [h1, h2, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a ha ↦ h3 a ha

/-- **Discrete geometric convolution convergence**: if `0 ≤ r < 1` and `a : ℕ → ℝ` is nonnegative
with `a k → 0`, then `∑ l ∈ Finset.range k, r ^ (k - 1 - l) * a l → 0` as `k → ∞`. -/
theorem tendsto_geom_conv_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {a : ℕ → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_lim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ l ∈ Finset.range k, r ^ (k - 1 - l) * a l) atTop (𝓝 0) := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have ha_bdd : ∃ M > 0, ∀ k, a k ≤ M := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha_lim 1 zero_lt_one
    refine ⟨1 + ∑ j ∈ Finset.range N, a j,
      by linarith [Finset.sum_nonneg (s := Finset.range N) fun j _ ↦ ha_nn j], fun k ↦ ?_⟩
    by_cases hk : k < N
    · have hle : a k ≤ ∑ j ∈ Finset.range N, a j :=
        Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_range.mpr hk)
      linarith
    · have hlt := hN k (not_lt.mp hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn k)] at hlt
      linarith [Finset.sum_nonneg (s := Finset.range N) fun j _ ↦ ha_nn j]
  obtain ⟨M, hM_pos, hM⟩ := ha_bdd
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ_pos : 0 < ε * (1 - r) / 2 := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ha_lim _ hδ_pos
  have hrpow : Tendsto (fun m : ℕ ↦ r ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hη_pos : 0 < ε * (1 - r) / (2 * M) := by positivity
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hrpow _ hη_pos
  refine ⟨N₁ + N₂ + 1, fun k hk ↦ ?_⟩
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.range k, r ^ (k - 1 - l) * a l :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (pow_nonneg hr0 _) (ha_nn l)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]
  have hN1_le : N₁ ≤ k := by omega
  have hsplit : ∑ l ∈ Finset.range k, r ^ (k - 1 - l) * a l =
      (∑ l ∈ Finset.range N₁, r ^ (k - 1 - l) * a l) +
        ∑ l ∈ Finset.Ico N₁ k, r ^ (k - 1 - l) * a l := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun l hl1 hl2 ↦ by
      rw [Finset.mem_range] at hl1; rw [Finset.mem_Ico] at hl2; omega)]
    congr 1; ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit]
  have hgeom_sum : ∀ n : ℕ, ∑ j ∈ Finset.range n, r ^ j ≤ (1 - r)⁻¹ := fun n ↦ by
    rw [geom_sum_eq hr1.ne, show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
      field_simp [sub_ne_zero.mpr hr1.ne, h1r_pos.ne']; ring, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr h1r_pos.le) (sub_le_self 1 (pow_nonneg hr0 n))
  have hhead : ∑ l ∈ Finset.range N₁, r ^ (k - 1 - l) * a l < ε / 2 := by
    have hpow_le : ∀ l ∈ Finset.range N₁,
        r ^ (k - 1 - l) * a l ≤ r ^ (k - N₁) * M * r ^ (N₁ - 1 - l) := fun l hl ↦ by
      have hl' : l < N₁ := Finset.mem_range.mp hl
      have hexp : k - 1 - l = (k - N₁) + (N₁ - 1 - l) := by omega
      rw [hexp, pow_add]
      have h1 : r ^ (k - N₁) * r ^ (N₁ - 1 - l) * a l ≤
          r ^ (k - N₁) * r ^ (N₁ - 1 - l) * M :=
        mul_le_mul_of_nonneg_left (hM l) (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _))
      linarith
    have h1 := Finset.sum_le_sum hpow_le
    rw [← Finset.mul_sum] at h1
    have hrev : ∑ l ∈ Finset.range N₁, r ^ (N₁ - 1 - l) = ∑ j ∈ Finset.range N₁, r ^ j := by
      refine Finset.sum_bij (fun l _ ↦ N₁ - 1 - l)
        (fun l hl ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hl; omega))
        (fun l₁ hl₁ l₂ hl₂ h ↦ by rw [Finset.mem_range] at hl₁ hl₂; omega)
        (fun j hj ↦ ⟨N₁ - 1 - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
          by rw [Finset.mem_range] at hj; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hrev] at h1
    have h2 : r ^ (k - N₁) * M * (∑ j ∈ Finset.range N₁, r ^ j) ≤
        r ^ (k - N₁) * M * (1 - r)⁻¹ :=
      mul_le_mul_of_nonneg_left (hgeom_sum N₁) (mul_nonneg (pow_nonneg hr0 _) hM_pos.le)
    have hrk : r ^ (k - N₁) < ε * (1 - r) / (2 * M) := by
      have hlt := hN₂ (k - N₁) (by omega)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr0 _)] at hlt
    have h3 : r ^ (k - N₁) * M * (1 - r)⁻¹ < ε / 2 := by
      have hmul : r ^ (k - N₁) * (M * (1 - r)⁻¹) <
          (ε * (1 - r) / (2 * M)) * (M * (1 - r)⁻¹) :=
        mul_lt_mul_of_pos_right hrk (by positivity)
      have heq : (ε * (1 - r) / (2 * M)) * (M * (1 - r)⁻¹) = ε / 2 := by
        field_simp [hM_pos.ne', h1r_pos.ne']
      linarith
    exact (h1.trans h2).trans_lt h3
  have htail : ∑ l ∈ Finset.Ico N₁ k, r ^ (k - 1 - l) * a l ≤ ε / 2 := by
    have h1 : ∑ l ∈ Finset.Ico N₁ k, r ^ (k - 1 - l) * a l ≤
        ∑ l ∈ Finset.Ico N₁ k, r ^ (k - 1 - l) * (ε * (1 - r) / 2) := by
      refine Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
      have hlt := hN₁ l (Finset.mem_Ico.mp hl).1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn l)] at hlt
      exact hlt.le
    rw [← Finset.sum_mul] at h1
    have hrev : ∑ l ∈ Finset.Ico N₁ k, r ^ (k - 1 - l) = ∑ j ∈ Finset.range (k - N₁), r ^ j := by
      refine Finset.sum_bij (fun l _ ↦ k - 1 - l)
        (fun l hl ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hl; omega))
        (fun l₁ hl₁ l₂ hl₂ h ↦ by rw [Finset.mem_Ico] at hl₁ hl₂; omega)
        (fun j hj ↦ ⟨k - 1 - j, Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hj; omega),
          by rw [Finset.mem_range] at hj; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hrev] at h1
    have h2 : (∑ j ∈ Finset.range (k - N₁), r ^ j) * (ε * (1 - r) / 2) ≤
        (1 - r)⁻¹ * (ε * (1 - r) / 2) :=
      mul_le_mul_of_nonneg_right (hgeom_sum (k - N₁)) hδ_pos.le
    have heq : (1 - r)⁻¹ * (ε * (1 - r) / 2) = ε / 2 := by field_simp [h1r_pos.ne']
    linarith
  linarith

end FiniteSupportCondExp

end Papers.arxiv_2307_05287
