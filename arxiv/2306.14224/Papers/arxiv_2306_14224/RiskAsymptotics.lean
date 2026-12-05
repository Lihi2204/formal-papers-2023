module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stettner, "Long run stochastic
   control problems with general discounting", arXiv:2306.14224,
   https://arxiv.org/abs/2306.14224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14224.LargeDeviationInvariant
public import Papers.arxiv_2306_14224.RiskContinuousApprox

/-!
# Vanishing-Risk Asymptotics via Large Deviations (`Theorem 5`)

Formalization of Theorem `\ref{thm5}` (Section 4, lines 709–749) of Łukasz Stettner, *Long run
stochastic control problems with general discounting* (`arXiv:2306.14224`).

## Main declarations

- `Papers.«arxiv-2306.14224».thm5`: under `(A.3)` and `[TietzeExtension U]`,
  1. $\lim_{\gamma \to 0^-} v^{\gamma, g}(k, x) = \lambda$,
  2. every $\varepsilon$-optimal continuous stationary control for $\lambda$ is
     $(2\varepsilon)$-optimal for $I_{k, x}^{\gamma, g}$ when $\gamma < 0$ is sufficiently close
     to $0$, and
  3. for every continuous stationary control $u \in C(E, U)$,
     $\lim_{\gamma \to 0^+} I_{k, x}^{\gamma, g}(u) = \lim_{\gamma \to 0^+} I_x^\gamma(u)
       = \lambda^u$.

## Source correspondence

Corresponds to `Ge.tex` (`arXiv:2306.14224`, Section 4 lines
709–749, Equations `\eqref{pconver}`–`\eqref{iiin}`).

## Formalization notes

In Theorem `\ref{thm5}` (`Ge.tex`, line 709), the source assumes only that $U$ is compact without
`[TietzeExtension U]` needed to extend continuous restrictions from compact subsets of $E$ to
$C(E, U)$ (inherited from Proposition `\ref{prop1}`). See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2306_14224

universe u v

/-! ### 1. Vanishing-Risk Asymptotics via Large Deviations (`Theorem 5`) -/

section VanishingRiskAsymptotics

private lemma rawSpan_stationaryStepIter_le {E U : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [Nonempty E] [MetricSpace U] [MeasurableSpace U]
    [OpensMeasurableSpace (E × U)]
    {P : Kernel (E × U) E} [IsMarkovKernel P] {Δ : ℝ} (hA1 : SatisfiesA1 P Δ)
    (u : E → U) (hu : Measurable u) :
    ∀ (m : ℕ) (g : E → ℝ) (_hg : Measurable g)
      (_hA : BddAbove (Set.range g)) (_hB : BddBelow (Set.range g)),
      rawSpan (stationaryStepIter P u m g) ≤ Δ ^ m * rawSpan g
  | 0, _, _, _, _ => by simp [stationaryStepIter]
  | m + 1, g, hg, hA, hB => by
    obtain ⟨Cg, hCg0, hCg⟩ : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ y, |g y| ≤ Cg := by
      obtain ⟨M₁, hM₁⟩ := hA
      obtain ⟨M₂, hM₂⟩ := hB
      refine ⟨max |M₁| |M₂|, le_max_of_le_left (abs_nonneg _), fun y ↦ ?_⟩
      have hy1 : g y ≤ M₁ := hM₁ ⟨y, rfl⟩
      have hy2 : M₂ ≤ g y := hM₂ ⟨y, rfl⟩
      rw [abs_le]
      constructor
      · linarith [neg_abs_le M₂, le_max_right |M₁| |M₂|]
      · linarith [le_abs_self M₁, le_max_left |M₁| |M₂|]
    have hm_meas : Measurable (stationaryStepIter P u m g) :=
      stationaryStepIter_measurable P u hu m hg
    have hm_bd : ∀ y, |stationaryStepIter P u m g y| ≤ Cg :=
      stationaryStepIter_abs_le P u hu m hg hCg0 hCg
    have hm_bddA : BddAbove (Set.range (stationaryStepIter P u m g)) :=
      ⟨Cg, by rintro _ ⟨y, rfl⟩; exact (abs_le.mp (hm_bd y)).2⟩
    have hm_bddB : BddBelow (Set.range (stationaryStepIter P u m g)) :=
      ⟨-Cg, by rintro _ ⟨y, rfl⟩; exact (abs_le.mp (hm_bd y)).1⟩
    calc
      rawSpan (stationaryStepIter P u (m + 1) g)
        ≤ Δ * rawSpan (stationaryStepIter P u m g) := by
          refine rawSpan_le_of_forall_sub_le fun x x' ↦ ?_
          exact integral_sub_integral_le_dobrushin_mul_rawSpan
            (fun {B} hB ↦ hA1.measure_sub_le x x' (u x) (u x') hB)
            hm_meas hm_bddA hm_bddB
      _ ≤ Δ * (Δ ^ m * rawSpan g) :=
          mul_le_mul_of_nonneg_left
            (rawSpan_stationaryStepIter_le hA1 u hu m g hg hA hB) hA1.nonneg
      _ = Δ ^ (m + 1) * rawSpan g := by rw [pow_succ']; ring

private lemma integral_state_eq_stationaryStepIter {E U : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSingletonClass E]
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (u : E → U) (hu : Measurable u) :
    ∀ (m : ℕ) {f : E → ℝ} (_hf : Measurable f) {Cf : ℝ} (_hCf : ∀ y, |f y| ≤ Cf) (x : E),
      ∫ ω, f (ω m).1 ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu) =
        stationaryStepIter P u m f x
  | 0, _, hf, _, _, x => integral_trajMeasure_state_zero P x _ hf
  | m + 1, f, hf, Cf, hCf, x => by
    have h1 := integral_trajMeasure_mul_state P x
      (AdmissibleStrategy.ofStationary u hu) m
      (G := fun _ ↦ (1 : ℝ)) (CG := 1) measurable_const (fun _ ↦ by norm_num)
      (g := f) (Cg := Cf) hf hCf
    simp only [one_mul] at h1
    rw [h1]
    have hae : ∀ᵐ ω ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu),
        ∫ y, f y ∂P (ω m) = stationaryStepIter P u 1 f (ω m).1 := by
      filter_upwards [trajMeasure_ae_ofMarkov P x 0 (fun _ ↦ u) (fun _ ↦ hu) m] with ω hact
      have hq : ω m = ((ω m).1, u (ω m).1) := Prod.ext rfl hact
      simp only [stationaryStepIter_succ, stationaryStepIter_zero]
      rw [hq]
    rw [integral_congr_ae hae,
      integral_state_eq_stationaryStepIter P u hu m
        (stationaryStepIter_measurable P u hu 1 hf)
        (stationaryStepIter_abs_le P u hu 1 hf
          ((abs_nonneg (f x)).trans (hCf x)) hCf) x,
      stationaryStepIter_succ_right]

private lemma abs_stationaryStepIter_sub_avgReward_le {E U : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSingletonClass E] [Nonempty E]
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [OpensMeasurableSpace (E × U)]
    {P : Kernel (E × U) E} [IsMarkovKernel P] {Δ : ℝ} (hA1 : SatisfiesA1 P Δ)
    (u : E → U) (hu : Measurable u) (g : E →ᵇ ℝ) (x₀ y : E) (m : ℕ) :
    |stationaryStepIter P u m (BoundedMeasurable.ofBCF g) y -
      avgReward P (g.compContinuous ⟨Prod.fst, continuous_fst⟩) x₀
        (AdmissibleStrategy.ofStationary u hu)| ≤
      Δ ^ m * rawSpan g := by
  let g_ext : (E × U) →ᵇ ℝ := g.compContinuous ⟨Prod.fst, continuous_fst⟩
  obtain ⟨w_g, lam_g, _, hpois_g, hval_g⟩ := cor3 hA1 g_ext u hu
  rw [(hval_g x₀).1]
  let gm : E → ℝ := stationaryStepIter P u m (BoundedMeasurable.ofBCF g)
  have hgm_meas : Measurable gm :=
    stationaryStepIter_measurable P u hu m g.continuous.measurable
  have hgm_bd : ∀ z : E, |gm z| ≤ ‖g‖ := fun z ↦
    stationaryStepIter_abs_le P u hu m g.continuous.measurable (norm_nonneg g)
      (fun w ↦ g.norm_coe_le_norm w) z
  have hgm_bddB : BddBelow (Set.range gm) :=
    ⟨-‖g‖, by rintro _ ⟨z, rfl⟩; exact (abs_le.mp (hgm_bd z)).1⟩
  have hgm_bddA : BddAbove (Set.range gm) :=
    ⟨‖g‖, by rintro _ ⟨z, rfl⟩; exact (abs_le.mp (hgm_bd z)).2⟩
  have hgm_diff : ∀ j : ℕ, |gm y - stationaryStepIter P u (m + j) (BoundedMeasurable.ofBCF g) x₀| ≤
      Δ ^ m * rawSpan g := by
    intro j
    have hcomp : ∀ (r : ℕ) (x : E),
        stationaryStepIter P u (m + r) (BoundedMeasurable.ofBCF g) x =
          stationaryStepIter P u r gm x := by
      intro r
      induction r with
      | zero => intro x; rfl
      | succ r ih =>
        intro x
        rw [Nat.add_succ]
        simp only [stationaryStepIter_succ]
        simp_rw [ih]
    rw [hcomp j x₀, ← integral_state_eq_stationaryStepIter P u hu j hgm_meas hgm_bd x₀]
    let μj := trajMeasure P x₀ (AdmissibleStrategy.ofStationary u hu)
    have hint : Integrable (fun ω : ℕ → E × U ↦ gm (ω j).1) μj :=
      Integrable.of_bound
        (hgm_meas.comp (measurable_fst.comp (measurable_pi_apply j))).aestronglyMeasurable
        ‖g‖ (ae_of_all _ fun ω ↦ hgm_bd _)
    have hlow : ⨅ z : E, gm z ≤ ∫ ω, gm (ω j).1 ∂μj := by
      calc
        ⨅ z : E, gm z = ∫ _ω, ⨅ z : E, gm z ∂μj := by simp
        _ ≤ ∫ ω, gm (ω j).1 ∂μj :=
            integral_mono (integrable_const _) hint fun ω ↦ ciInf_le hgm_bddB _
    have hhigh : ∫ ω, gm (ω j).1 ∂μj ≤ ⨆ z : E, gm z := by
      calc
        ∫ ω, gm (ω j).1 ∂μj ≤ ∫ _ω, ⨆ z : E, gm z ∂μj :=
          integral_mono hint (integrable_const _) fun ω ↦ le_ciSup hgm_bddA _
        _ = ⨆ z : E, gm z := by simp
    have hy_low : ⨅ z : E, gm z ≤ gm y := ciInf_le hgm_bddB y
    have hy_high : gm y ≤ ⨆ z : E, gm z := le_ciSup hgm_bddA y
    have hspan_gm : rawSpan gm ≤ Δ ^ m * rawSpan g :=
      rawSpan_stationaryStepIter_le hA1 u hu m g g.continuous.measurable
        g.isBounded_range.bddAbove g.isBounded_range.bddBelow
    rw [rawSpan_def, rawSpan_def] at hspan_gm
    rw [rawSpan_def, abs_le]
    constructor <;> linarith
  have havg_lim :
      Tendsto (fun N : ℕ ↦
        (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
          stationaryStepIter P u (m + j) (BoundedMeasurable.ofBCF g) x₀) atTop (𝓝 lam_g) := by
    have hstep_eq : ∀ j : ℕ,
        stationaryStepIter P u (m + j) (BoundedMeasurable.ofBCF g) x₀ =
          ∫ ω, g_ext (ω (m + j)) ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u hu) := by
      intro j
      change stationaryStepIter P u (m + j) g x₀ =
        ∫ ω, g (ω (m + j)).1 ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u hu)
      exact (integral_state_eq_stationaryStepIter P u hu (m + j) g.continuous.measurable
        (fun z ↦ g.norm_coe_le_norm z) x₀).symm
    simp_rw [hstep_eq]
    have htail :
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
          ∫ ω, g_ext (ω (m + j)) ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u hu)) =
        fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ r ∈ Finset.range (m + N),
          ∫ ω, g_ext (ω r) ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u hu) -
          (N : ℝ)⁻¹ * ∑ r ∈ Finset.range m,
            ∫ ω, g_ext (ω r) ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u hu) := by
      ext N
      have hsplit : ∑ r ∈ Finset.range (m + N),
          ∫ ω, g_ext (ω r) ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u hu) =
        (∑ r ∈ Finset.range m,
          ∫ ω, g_ext (ω r) ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u hu)) +
        ∑ j ∈ Finset.range N,
          ∫ ω, g_ext (ω (m + j)) ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u hu) :=
        Finset.sum_range_add _ m N
      rw [hsplit, mul_add, add_sub_cancel_left]
    rw [htail]
    have hmain : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ r ∈ Finset.range (m + N),
        ∫ ω, g_ext (ω r) ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u hu))
        atTop (𝓝 lam_g) := by
      have h1 := (hval_g x₀).2.comp (tendsto_add_atTop_nat m)
      have h2 : Tendsto (fun N : ℕ ↦ ((m + N : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
        have h1' : Tendsto (fun N : ℕ ↦ (m : ℝ) * (N : ℝ)⁻¹ + 1) atTop (𝓝 1) :=
          ((tendsto_const_nhds.mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).add_const 1).trans_eq
            (by norm_num)
        refine h1'.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN_ne : (N : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hN_ne]
      have hprod := h2.mul h1
      rw [one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      dsimp only [Function.comp_apply]
      have hN_ne : (N : ℝ) ≠ 0 := by positivity
      have hmN_ne : ((m + N : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.add_comm N m]
      field_simp [hN_ne, hmN_ne]
      have hsum_int : ∀ s : Finset ℕ,
          ∫ ω, ∑ r ∈ s, g_ext (ω r)
            ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u hu) =
          ∑ r ∈ s, ∫ ω, g_ext (ω r)
            ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u hu) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          have hint_a : Integrable (fun ω' : ℕ → E × U ↦ g_ext (ω' a))
              (trajMeasure P x₀ (AdmissibleStrategy.ofStationary u hu)) :=
            Integrable.of_bound
              (g_ext.continuous.measurable.comp (measurable_pi_apply a)).aestronglyMeasurable
              ‖g_ext‖ (ae_of_all _ fun ω ↦ g_ext.norm_coe_le_norm _)
          have hint_s : Integrable (fun ω' : ℕ → E × U ↦ ∑ r ∈ s, g_ext (ω' r))
              (trajMeasure P x₀ (AdmissibleStrategy.ofStationary u hu)) :=
            Integrable.of_bound
              (Finset.measurable_sum s fun r _ ↦
                g_ext.continuous.measurable.comp (measurable_pi_apply r)).aestronglyMeasurable
              (s.card * ‖g_ext‖) (ae_of_all _ fun ω ↦
                (Finset.abs_sum_le_sum_abs _ _).trans
                  ((Finset.sum_le_sum fun r _ ↦ g_ext.norm_coe_le_norm (ω r)).trans_eq
                    (by simp)))
          rw [integral_add hint_a hint_s, ih]
      exact hsum_int (Finset.range (m + N))
    have hconst_zero : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ r ∈ Finset.range m,
        ∫ ω, g_ext (ω r) ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u hu))
        atTop (𝓝 0) :=
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (∑ r ∈ Finset.range m,
          ∫ ω, g_ext (ω r) ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u hu))).trans_eq
        (congrArg 𝓝 (zero_mul _))
    have hsub := hmain.sub hconst_zero
    rwa [sub_zero] at hsub
  have hcesaro_bound : ∀ {N : ℕ} (hN : 1 ≤ N),
      |gm y - (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
        stationaryStepIter P u (m + j) (BoundedMeasurable.ofBCF g) x₀| ≤
      Δ ^ m * rawSpan g := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hid : gm y - (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
        stationaryStepIter P u (m + j) (BoundedMeasurable.ofBCF g) x₀ =
        (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
          (gm y - stationaryStepIter P u (m + j) (BoundedMeasurable.ofBCF g) x₀) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
      congr 1
      field_simp [hN_pos.ne']
    rw [hid, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    calc
      (N : ℝ)⁻¹ * |∑ j ∈ Finset.range N,
          (gm y - stationaryStepIter P u (m + j) (BoundedMeasurable.ofBCF g) x₀)|
        ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
            |gm y - stationaryStepIter P u (m + j) (BoundedMeasurable.ofBCF g) x₀| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _j ∈ Finset.range N, (Δ ^ m * rawSpan g) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hgm_diff j)
            (inv_nonneg.mpr hN_pos.le)
      _ = Δ ^ m * rawSpan g := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hN_pos.ne']
  have hlim_diff : Tendsto (fun N : ℕ ↦
      |gm y - (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
        stationaryStepIter P u (m + j) (BoundedMeasurable.ofBCF g) x₀|)
      atTop (𝓝 |gm y - lam_g|) :=
    (continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp havg_lim
  rw [← tendsto_add_atTop_iff_nat 1] at hlim_diff
  exact le_of_tendsto' hlim_diff fun N ↦ hcesaro_bound (Nat.le_add_left 1 N)

private lemma exists_unique_invariant_of_satisfiesA3 {E U : Type*} [MetricSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass E] [Nonempty E]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    [OpensMeasurableSpace (E × U)] [MeasurableEq U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {η : Measure E} {p : (E × U) → E → ℝ} {M : ℝ} (hA3 : SatisfiesA3 P η p M)
    (u : C(E, U)) (x₀ : E) :
    ∃ μ : ProbabilityMeasure E,
      (∀ g : E →ᵇ ℝ,
        ∫ x, (∫ y, g y ∂P (x, u x)) ∂(μ : Measure E) = ∫ x, g x ∂(μ : Measure E)) ∧
      (∀ ν : ProbabilityMeasure E,
        (∀ g : E →ᵇ ℝ,
          ∫ x, (∫ y, g y ∂P (x, u x)) ∂(ν : Measure E) = ∫ x, g x ∂(ν : Measure E)) →
        ν = μ) ∧
      (∀ (c : (E × U) →ᵇ ℝ),
        ∫ x, c (x, u x) ∂(μ : Measure E) =
          avgReward P c x₀ (AdmissibleStrategy.ofStationary u u.continuous.measurable)) := by
  have := hA3.isProb
  have hA1 := hA3.satisfiesA1
  have hmeas_proj : ∀ n : ℕ, Measurable (fun ω : ℕ → E × U ↦ (ω (n + 1)).1) := fun n ↦
    measurable_fst.comp (measurable_pi_apply (n + 1))
  let ν_seq : ℕ → ProbabilityMeasure E := fun n ↦
    ⟨(trajMeasure P x₀ (AdmissibleStrategy.ofStationary u u.continuous.measurable)).map
      (fun ω : ℕ → E × U ↦ (ω (n + 1)).1),
      ⟨by rw [Measure.map_apply (hmeas_proj n) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩⟩
  have hν_le_Mη : ∀ (n : ℕ) {B : Set E},
      MeasurableSet B → (ν_seq n : Measure E) B ≤ ENNReal.ofReal M * η B := by
    intro n B hB
    change ((trajMeasure P x₀ (AdmissibleStrategy.ofStationary u u.continuous.measurable)).map
      (fun ω : ℕ → E × U ↦ (ω (n + 1)).1)) B ≤ ENNReal.ofReal M * η B
    rw [Measure.map_apply (hmeas_proj n) hB]
    have h_ind_eq :
        (trajMeasure P x₀ (AdmissibleStrategy.ofStationary u u.continuous.measurable))
          ((fun ω : ℕ → E × U ↦ (ω (n + 1)).1) ⁻¹' B) =
        ∫⁻ ω, ENNReal.ofReal (B.indicator (fun _ ↦ (1 : ℝ)) (ω (n + 1)).1)
          ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u u.continuous.measurable) := by
      have h_eq_ind : (fun ω : ℕ → E × U ↦
          ENNReal.ofReal (B.indicator (fun _ ↦ (1 : ℝ)) (ω (n + 1)).1)) =
          (((fun ω : ℕ → E × U ↦ (ω (n + 1)).1) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
        ext ω
        by_cases hω : (ω (n + 1)).1 ∈ B <;> simp [hω]
      rw [h_eq_ind, lintegral_indicator ((hmeas_proj n) hB), lintegral_const,
        Measure.restrict_apply_univ, one_mul]
    rw [h_ind_eq]
    have h_real := integral_trajMeasure_mul_state P x₀
      (AdmissibleStrategy.ofStationary u u.continuous.measurable) n
      (G := fun _ ↦ (1 : ℝ)) (CG := 1) measurable_const (fun _ ↦ by norm_num)
      (g := B.indicator (fun _ ↦ (1 : ℝ))) (Cg := 1)
      ((measurable_const (a := (1 : ℝ))).indicator hB)
      (fun y ↦ by by_cases hy : y ∈ B <;> simp [hy])
    have hint_g : Integrable (fun ω : ℕ → E × U ↦
        (1 : ℝ) * B.indicator (fun _ ↦ (1 : ℝ)) (ω (n + 1)).1)
        (trajMeasure P x₀ (AdmissibleStrategy.ofStationary u u.continuous.measurable)) :=
      Integrable.of_bound
        (measurable_const.mul
          (((measurable_const (a := (1 : ℝ))).indicator hB).comp
            (hmeas_proj n))).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by by_cases hω : (ω (n + 1)).1 ∈ B <;> simp [hω])
    rw [← ofReal_integral_eq_lintegral_ofReal (by simpa using hint_g)
      (ae_of_all _ fun ω ↦ by by_cases hω : (ω (n + 1)).1 ∈ B <;> simp [hω])]
    have h1 : ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (ω (n + 1)).1
        ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u u.continuous.measurable) =
        ∫ ω, (P (ω n)).real B
          ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u u.continuous.measurable) := by
      simpa [integral_indicator hB] using h_real
    rw [h1]
    have hker_le : ∀ q : E × U, (P q).real B ≤ M * η.real B := fun q ↦ by
      have hPq : P q B ≤ ENNReal.ofReal M * η B := by
        rw [hA3.kernel_eq q B hB]
        calc
          ∫⁻ y in B, ENNReal.ofReal (p q y) ∂η
            ≤ ∫⁻ _y in B, ENNReal.ofReal M ∂η :=
              setLIntegral_mono' hB fun y _ ↦ ENNReal.ofReal_le_ofReal (hA3.density_upper q y)
          _ = ENNReal.ofReal M * η B := by rw [setLIntegral_const]
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top η B)) hPq
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA3.M_pos.le] at hto
    have h_int_le :
        ∫ ω, (P (ω n)).real B
          ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u u.continuous.measurable) ≤
        M * η.real B := by
      calc
        ∫ ω, (P (ω n)).real B
            ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u u.continuous.measurable)
          ≤ ∫ _ω, M * η.real B
              ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u u.continuous.measurable) :=
            integral_mono
              (Integrable.of_bound
                ((Measure.measurable_measure.mp (Kernel.measurable P) B hB).ennreal_toReal.comp
                  (measurable_pi_apply n)).aestronglyMeasurable
                1 (ae_of_all _ fun ω ↦ by
                  rw [Real.norm_eq_abs,
                    abs_of_nonneg (by unfold Measure.real; exact ENNReal.toReal_nonneg)]
                  exact (ENNReal.toReal_mono (measure_ne_top _ _)
                    (measure_mono (Set.subset_univ B))).trans_eq (by simp)))
              (integrable_const _) (fun ω ↦ hker_le (ω n))
        _ = M * η.real B := by simp
    calc
      ENNReal.ofReal (∫ ω, (P (ω n)).real B
          ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u u.continuous.measurable))
        ≤ ENNReal.ofReal (M * η.real B) := ENNReal.ofReal_le_ofReal h_int_le
      _ = ENNReal.ofReal M * η B := by
          rw [ENNReal.ofReal_mul hA3.M_pos.le, Measure.real_def,
            ENNReal.ofReal_toReal (measure_ne_top η B)]
  have htight : IsTightMeasureSet {m : Measure E | ∃ n : ℕ, m = (ν_seq n : Measure E)} := by
    rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_top_or_lt_top ε with rfl | hε_top
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    · have hη_tight : IsTightMeasureSet ({η} : Set (Measure E)) := isTightMeasureSet_singleton
      rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hη_tight
      have hεM_pos : 0 < ε / ENNReal.ofReal M :=
        ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top
      obtain ⟨Km, hKm_comp, hKm⟩ := hη_tight (ε / ENNReal.ofReal M) hεM_pos
      refine ⟨Km, hKm_comp, ?_⟩
      rintro _ ⟨n, rfl⟩
      calc
        (ν_seq n : Measure E) Kmᶜ ≤ ENNReal.ofReal M * η Kmᶜ :=
          hν_le_Mη n hKm_comp.measurableSet.compl
        _ ≤ ENNReal.ofReal M * (ε / ENNReal.ofReal M) :=
            mul_le_mul_of_nonneg_left (hKm η (Set.mem_singleton η)) (by positivity)
        _ = ε :=
            ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hA3.M_pos).ne' ENNReal.ofReal_ne_top
  have hcomp : IsCompact (closure (Set.range ν_seq)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    refine htight.subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  have h_ev_mem : Filter.map ν_seq atTop ≤ 𝓟 (closure (Set.range ν_seq)) :=
    Filter.tendsto_principal.mpr
      (Filter.Eventually.of_forall fun n ↦ subset_closure ⟨n, rfl⟩)
  obtain ⟨μ, _, hμ_cl⟩ := hcomp.exists_clusterPt h_ev_mem
  have hμ_eval : ∀ g : E →ᵇ ℝ,
      ∫ x, g x ∂(μ : Measure E) =
        avgReward P (g.compContinuous ⟨Prod.fst, continuous_fst⟩) x₀
          (AdmissibleStrategy.ofStationary u u.continuous.measurable) := by
    intro g
    let lam_g := avgReward P (g.compContinuous ⟨Prod.fst, continuous_fst⟩) x₀
      (AdmissibleStrategy.ofStationary u u.continuous.measurable)
    have h_int_ν : ∀ n : ℕ,
        ∫ y, g y ∂(ν_seq n : Measure E) =
          stationaryStepIter P u (n + 1) (BoundedMeasurable.ofBCF g) x₀ := by
      intro n
      change ∫ y, g y ∂((trajMeasure P x₀
        (AdmissibleStrategy.ofStationary u u.continuous.measurable)).map
        (fun ω : ℕ → E × U ↦ (ω (n + 1)).1)) = _
      rw [integral_map (hmeas_proj n).aemeasurable g.continuous.measurable.aestronglyMeasurable]
      exact integral_state_eq_stationaryStepIter P u u.continuous.measurable (n + 1)
        g.continuous.measurable (fun z ↦ g.norm_coe_le_norm z) x₀
    have htend2 : Tendsto (fun n : ℕ ↦ ∫ y, g y ∂(ν_seq n : Measure E)) atTop (𝓝 lam_g) := by
      simp_rw [h_int_ν]
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpow : Tendsto (fun n : ℕ ↦
          (ProbabilityTheory.dobrushinCoeff P) ^ (n + 1) * rawSpan g) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hA1.nonneg hA1.lt_one).comp
          (tendsto_add_atTop_nat 1)).mul_const (rawSpan g)
      obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hpow ε hε
      refine ⟨M₀, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 := abs_stationaryStepIter_sub_avgReward_le hA1 u u.continuous.measurable g x₀ x₀
        (n + 1)
      have h2 := hM₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hA1.nonneg _)
        (rawSpan_nonneg g.isBounded_range.bddAbove g.isBounded_range.bddBelow))] at h2
      exact h1.trans_lt h2
    exact eq_of_nhds_neBot
      ((hμ_cl.map (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousAt
        tendsto_map).mono htend2)
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro g
    let Kg : E →ᵇ ℝ :=
      { toFun := fun y ↦ ∫ z, g z ∂P (y, u y)
        continuous_toFun := (hA3.satisfiesA2 g).comp (continuous_id.prodMk u.continuous)
        map_bounded' := ⟨2 * ‖g‖, fun y₁ y₂ ↦ by
          rw [Real.dist_eq]
          have hb : ∀ y : E, |∫ z, g z ∂P (y, u y)| ≤ ‖g‖ := fun y ↦
            (abs_integral_le_integral_abs).trans
              ((integral_mono (g.integrable _).abs (integrable_const _)
                fun z ↦ g.norm_coe_le_norm z).trans (by simp))
          linarith [abs_sub (∫ z, g z ∂P (y₁, u y₁)) (∫ z, g z ∂P (y₂, u y₂)), hb y₁, hb y₂]⟩ }
    change ∫ x, Kg x ∂(μ : Measure E) = ∫ x, g x ∂(μ : Measure E)
    rw [hμ_eval Kg, hμ_eval g]
    have h_iter_eq : ∀ (n : ℕ) (x : E),
        stationaryStepIter P u n (BoundedMeasurable.ofBCF Kg) x =
          stationaryStepIter P u (n + 1) (BoundedMeasurable.ofBCF g) x := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        simp only [stationaryStepIter_succ, ih]
    have ht1 : Tendsto (fun n : ℕ ↦
        stationaryStepIter P u n (BoundedMeasurable.ofBCF Kg) x₀) atTop
        (𝓝 (avgReward P (Kg.compContinuous ⟨Prod.fst, continuous_fst⟩) x₀
          (AdmissibleStrategy.ofStationary u u.continuous.measurable))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpow : Tendsto (fun n : ℕ ↦
          (ProbabilityTheory.dobrushinCoeff P) ^ n * rawSpan Kg) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hA1.nonneg hA1.lt_one).mul_const _
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 := abs_stationaryStepIter_sub_avgReward_le hA1 u u.continuous.measurable Kg x₀ x₀ n
      have h2 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hA1.nonneg _)
        (rawSpan_nonneg Kg.isBounded_range.bddAbove Kg.isBounded_range.bddBelow))] at h2
      exact h1.trans_lt h2
    have ht2 : Tendsto (fun n : ℕ ↦
        stationaryStepIter P u (n + 1) (BoundedMeasurable.ofBCF g) x₀) atTop
        (𝓝 (avgReward P (g.compContinuous ⟨Prod.fst, continuous_fst⟩) x₀
          (AdmissibleStrategy.ofStationary u u.continuous.measurable))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpow : Tendsto (fun n : ℕ ↦
          (ProbabilityTheory.dobrushinCoeff P) ^ (n + 1) * rawSpan g) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hA1.nonneg hA1.lt_one).comp
          (tendsto_add_atTop_nat 1)).mul_const _
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 := abs_stationaryStepIter_sub_avgReward_le hA1 u u.continuous.measurable g x₀ x₀
        (n + 1)
      have h2 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hA1.nonneg _)
        (rawSpan_nonneg g.isBounded_range.bddAbove g.isBounded_range.bddBelow))] at h2
      exact h1.trans_lt h2
    simp_rw [fun n ↦ h_iter_eq n x₀] at ht1
    exact tendsto_nhds_unique ht1 ht2
  · intro ν hν_inv
    have h_all_bcf : ∀ g : E →ᵇ ℝ,
        ∫ y, g y ∂(ν : Measure E) = ∫ y, g y ∂(μ : Measure E) := by
      intro g
      rw [hμ_eval g]
      have hinv_iter : ∀ n : ℕ,
          ∫ y, g y ∂(ν : Measure E) =
            ∫ y, stationaryStepIter P u n (BoundedMeasurable.ofBCF g) y ∂(ν : Measure E) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [ih]
          have h_one_step :
              ∫ y, stationaryStepIter P u (n + 1) (BoundedMeasurable.ofBCF g) y ∂(ν : Measure E) =
                ∫ y, stationaryStepIter P u n (BoundedMeasurable.ofBCF g) y ∂(ν : Measure E) := by
            clear ih
            induction n generalizing g with
            | zero => exact hν_inv g
            | succ m ihm =>
              let Kg : E →ᵇ ℝ :=
                { toFun := fun y ↦ ∫ z, g z ∂P (y, u y)
                  continuous_toFun := (hA3.satisfiesA2 g).comp (continuous_id.prodMk u.continuous)
                  map_bounded' := ⟨2 * ‖g‖, fun y₁ y₂ ↦ by
                    rw [Real.dist_eq]
                    have hb : ∀ y : E, |∫ z, g z ∂P (y, u y)| ≤ ‖g‖ := fun y ↦
                      (abs_integral_le_integral_abs).trans
                        ((integral_mono (g.integrable _).abs (integrable_const _)
                          fun z ↦ g.norm_coe_le_norm z).trans (by simp))
                    linarith [abs_sub (∫ z, g z ∂P (y₁, u y₁)) (∫ z, g z ∂P (y₂, u y₂)),
                      hb y₁, hb y₂]⟩ }
              have hstep_kg : ∀ (r : ℕ) (x : E),
                  stationaryStepIter P u (r + 1) (BoundedMeasurable.ofBCF g) x =
                    stationaryStepIter P u r (BoundedMeasurable.ofBCF Kg) x := by
                intro r
                induction r with
                | zero => intro x; rfl
                | succ r ihr =>
                  intro x
                  simp only [stationaryStepIter_succ]
                  congr 1
                  ext y
                  exact ihr y
              simp_rw [hstep_kg]
              exact ihm Kg
          exact h_one_step.symm
      have htend_const : Tendsto (fun _ : ℕ ↦ ∫ y, g y ∂(ν : Measure E)) atTop
          (𝓝 (avgReward P (g.compContinuous ⟨Prod.fst, continuous_fst⟩) x₀
            (AdmissibleStrategy.ofStationary u u.continuous.measurable))) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hpow : Tendsto (fun n : ℕ ↦
            (ProbabilityTheory.dobrushinCoeff P) ^ n * rawSpan g) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hA1.nonneg hA1.lt_one).mul_const _
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, hinv_iter n]
        let lam_g := avgReward P (g.compContinuous ⟨Prod.fst, continuous_fst⟩) x₀
          (AdmissibleStrategy.ofStationary u u.continuous.measurable)
        have hdiff :
            |(∫ y, stationaryStepIter P u n (BoundedMeasurable.ofBCF g) y ∂(ν : Measure E)) -
              lam_g| ≤ (ProbabilityTheory.dobrushinCoeff P) ^ n * rawSpan g := by
          have hint_n : Integrable
              (stationaryStepIter P u n (BoundedMeasurable.ofBCF g)) (ν : Measure E) :=
            Integrable.of_bound
              (stationaryStepIter_measurable P u u.continuous.measurable n
                g.continuous.measurable).aestronglyMeasurable
              ‖g‖ (ae_of_all _ fun y ↦ stationaryStepIter_abs_le P u u.continuous.measurable n
                g.continuous.measurable (norm_nonneg g) (fun z ↦ g.norm_coe_le_norm z) y)
          have h1 : (∫ y, stationaryStepIter P u n (BoundedMeasurable.ofBCF g) y ∂(ν : Measure E)) -
              lam_g =
              ∫ y, (stationaryStepIter P u n (BoundedMeasurable.ofBCF g) y - lam_g)
                ∂(ν : Measure E) := by
            rw [integral_sub hint_n (integrable_const _), integral_const,
              Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
          rw [h1]
          exact (abs_integral_le_integral_abs).trans
            ((integral_mono (hint_n.sub (integrable_const _)).abs (integrable_const _)
              (fun y ↦ abs_stationaryStepIter_sub_avgReward_le hA1 u u.continuous.measurable
                g x₀ y n)).trans_eq
              (by rw [integral_const, Measure.real_def, measure_univ,
                ENNReal.toReal_one, smul_eq_mul, one_mul]))
        have h2 := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hA1.nonneg _)
          (rawSpan_nonneg g.isBounded_range.bddAbove g.isBounded_range.bddBelow))] at h2
        exact hdiff.trans_lt h2
      exact tendsto_nhds_unique tendsto_const_nhds htend_const
    ext B hB
    have hclosed : ∀ F : Set E, IsClosed F →
        (ν : Measure E) F = (μ : Measure E) F := by
      intro F hF
      rcases F.eq_empty_or_nonempty with rfl | hF_ne
      · simp
      · let g : ℕ → E →ᵇ ℝ := fun n ↦
          { toFun := fun x ↦ max 0 (1 - (n : ℝ) * Metric.infDist x F)
            continuous_toFun := continuous_const.max
              (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt F)))
            map_bounded' := ⟨2, fun x y ↦ by
              have hx0 : 0 ≤ max 0 (1 - (n : ℝ) * Metric.infDist x F) := le_max_left _ _
              have hx1 : max 0 (1 - (n : ℝ) * Metric.infDist x F) ≤ 1 :=
                max_le zero_le_one (by nlinarith [Metric.infDist_nonneg (x := x) (s := F),
                  (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
              have hy0 : 0 ≤ max 0 (1 - (n : ℝ) * Metric.infDist y F) := le_max_left _ _
              have hy1 : max 0 (1 - (n : ℝ) * Metric.infDist y F) ≤ 1 :=
                max_le zero_le_one (by nlinarith [Metric.infDist_nonneg (x := y) (s := F),
                  (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
              rw [Real.dist_eq, abs_le]; constructor <;> linarith⟩ }
        have hlim : ∀ (ρ : ProbabilityMeasure E),
            Tendsto (fun n : ℕ ↦ ∫ x, g n x ∂(ρ : Measure E)) atTop
              (𝓝 ((ρ : Measure E).real F)) := by
          intro ρ
          have h_ind : ∫ x, F.indicator (fun _ ↦ (1 : ℝ)) x ∂(ρ : Measure E) =
              (ρ : Measure E).real F := by
            rw [integral_indicator hF.measurableSet]; simp [Measure.real]
          rw [← h_ind]
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (fun n ↦ (g n).continuous.measurable.aestronglyMeasurable)
            (integrable_const (1 : ℝ))
            (fun n ↦ ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
              exact max_le zero_le_one (by nlinarith [Metric.infDist_nonneg (x := x) (s := F),
                (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
            (ae_of_all _ fun x ↦ ?_)
          by_cases hx : x ∈ F
          · simp [g, (hF.mem_iff_infDist_zero hF_ne).mp hx, hx]
          · have hd_pos : 0 < Metric.infDist x F :=
              lt_of_le_of_ne Metric.infDist_nonneg
                (Ne.symm fun h0 ↦ hx ((hF.mem_iff_infDist_zero hF_ne).mpr h0))
            have hev : ∀ᶠ n : ℕ in atTop, g n x = 0 := by
              obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x F)
              refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
              have hn' : 1 / Metric.infDist x F < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
              have hmul : 1 ≤ (n : ℝ) * Metric.infDist x F := by
                rw [div_lt_iff₀ hd_pos] at hn'; linarith
              simp [g, max_eq_left (by linarith : 1 - (n : ℝ) * Metric.infDist x F ≤ 0)]
            simpa [hx] using tendsto_const_nhds.congr' (hev.mono fun _ h0 ↦ h0.symm)
        have ht1 := hlim ν
        have ht2 := hlim μ
        simp_rw [h_all_bcf] at ht1
        have hreal := tendsto_nhds_unique ht1 ht2
        rwa [Measure.real_def, Measure.real_def,
          ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
    have hpi : IsPiSystem {F : Set E | IsClosed F} := fun _ h1 _ h2 _ ↦ h1.inter h2
    have hgen : (inferInstance : MeasurableSpace E) =
        MeasurableSpace.generateFrom {F : Set E | IsClosed F} :=
      BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed
    refine MeasurableSpace.induction_on_inter hgen hpi (by simp)
      (fun F hF ↦ hclosed F hF)
      (fun S hS hSeq ↦ ?_)
      (fun f hdisj hf hfeq ↦ ?_) B hB
    · rw [measure_compl hS (measure_ne_top _ _), measure_compl hS (measure_ne_top _ _),
        measure_univ, measure_univ, hSeq]
    · rw [measure_iUnion hdisj hf, measure_iUnion hdisj hf]
      simp_rw [hfeq]
  · intro c
    let cu : E →ᵇ ℝ :=
      { toFun := fun y ↦ c (y, u y)
        continuous_toFun := c.continuous.comp (continuous_id.prodMk u.continuous)
        map_bounded' := ⟨2 * ‖c‖, fun y₁ y₂ ↦ by
          have h1 := c.norm_coe_le_norm (y₁, u y₁)
          have h2 := c.norm_coe_le_norm (y₂, u y₂)
          rw [Real.norm_eq_abs] at h1 h2
          rw [Real.dist_eq]
          linarith [abs_sub (c (y₁, u y₁)) (c (y₂, u y₂))]⟩ }
    change ∫ x, cu x ∂(μ : Measure E) = _
    rw [hμ_eval cu]
    change liminf (fun n : ℕ ↦ (discountPartialSum (fun _ ↦ 1) 0 n)⁻¹ *
        ∫ ω, ∑ j ∈ Finset.range n, (1 : ℝ) * (cu.compContinuous ⟨Prod.fst, continuous_fst⟩) (ω j)
          ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u u.continuous.measurable)) atTop =
      liminf (fun n : ℕ ↦ (discountPartialSum (fun _ ↦ 1) 0 n)⁻¹ *
        ∫ ω, ∑ j ∈ Finset.range n, (1 : ℝ) * c (ω j)
          ∂trajMeasure P x₀ (AdmissibleStrategy.ofStationary u u.continuous.measurable)) atTop
    congr 1
    ext n
    congr 1
    refine integral_congr_ae ?_
    have hae_all : ∀ᵐ ω ∂trajMeasure P x₀
        (AdmissibleStrategy.ofStationary u u.continuous.measurable),
        ∀ j ∈ Finset.range n, (ω j).2 = u (ω j).1 :=
      ae_ball_iff (Finset.countable_toSet _) |>.mpr fun j _ ↦
        trajMeasure_ae_ofMarkov P x₀ 0 (fun _ ↦ u) (fun _ ↦ u.continuous.measurable) j
    filter_upwards [hae_all] with ω hact
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hq : ω j = ((ω j).1, u (ω j).1) := Prod.ext rfl (hact j hj)
    change (1 : ℝ) * c ((ω j).1, u (ω j).1) = (1 : ℝ) * c (ω j)
    rw [← hq]

private lemma integral_exp_sum_pos_local {E U : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [TopologicalSpace U] [MeasurableSpace U]
    [OpensMeasurableSpace (E × U)] (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (γ : ℝ) (k n : ℕ) (x : E) (V : AdmissibleStrategy E U) :
    0 < ∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)) ∂trajMeasure P x V := by
  let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
  have hYn_meas : Measurable Yn :=
    Finset.measurable_sum (Finset.range n) fun j _ ↦
      (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
  have hYn_bd : ∀ ω, |Yn ω| ≤ (n : ℝ) * ‖c‖ := fun ω ↦ by
    calc
      |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hφ.nonneg _), ← Real.norm_eq_abs]
          exact (mul_le_mul (hφ.le_one _) (c.norm_coe_le_norm _)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = (n : ℝ) * ‖c‖ := by simp
  have hint : Integrable (fun ω ↦ Real.exp (γ * Yn ω)) (trajMeasure P x V) :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp (hYn_meas.const_mul γ)).aestronglyMeasurable
      (Real.exp (|γ| * ((n : ℝ) * ‖c‖))) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hYn_bd ω) (abs_nonneg γ))))
  have hlow : Real.exp (-(|γ| * ((n : ℝ) * ‖c‖))) ≤
      ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
    calc
      Real.exp (-(|γ| * ((n : ℝ) * ‖c‖)))
        = ∫ _ω, Real.exp (-(|γ| * ((n : ℝ) * ‖c‖))) ∂trajMeasure P x V := by simp
      _ ≤ ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
          integral_mono (integrable_const _) hint fun ω ↦ Real.exp_le_exp.mpr (by
            have h1 : -(|γ| * |Yn ω|) ≤ γ * Yn ω := neg_le_of_abs_le (by rw [abs_mul])
            have h2 : |γ| * |Yn ω| ≤ |γ| * ((n : ℝ) * ‖c‖) :=
              mul_le_mul_of_nonneg_left (hYn_bd ω) (abs_nonneg γ)
            linarith)
  exact lt_of_lt_of_le (Real.exp_pos _) hlow

private lemma abs_normalized_riskDiscount_le_local {E U : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [TopologicalSpace U] [MeasurableSpace U]
    [OpensMeasurableSpace (E × U)] (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    {γ : ℝ} (hγ : γ ≠ 0) (k : ℕ) (x : E) (V : AdmissibleStrategy E U) {n : ℕ} (hn : 1 ≤ n) :
    |(γ * discountPartialSum φ k n)⁻¹ *
      Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
        ∂trajMeasure P x V)| ≤ ‖c‖ := by
  have hsum_pos := hφ.partialSum_pos k hn
  let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
  have hYn_meas : Measurable Yn :=
    Finset.measurable_sum (Finset.range n) fun j _ ↦
      (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
  have hYn_bd : ∀ ω, |Yn ω| ≤ discountPartialSum φ k n * ‖c‖ := fun ω ↦ by
    calc
      |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range n, φ (k + j) * ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hφ.nonneg _), ← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (hφ.nonneg _)
      _ = discountPartialSum φ k n * ‖c‖ := by
          rw [← Finset.sum_mul, sum_range_discount_eq]
  have hint : Integrable (fun ω ↦ Real.exp (γ * Yn ω)) (trajMeasure P x V) :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp (hYn_meas.const_mul γ)).aestronglyMeasurable
      (Real.exp (|γ| * (discountPartialSum φ k n * ‖c‖))) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hYn_bd ω) (abs_nonneg γ))))
  have hZ_low : Real.exp (-(|γ| * discountPartialSum φ k n * ‖c‖)) ≤
      ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
    calc
      Real.exp (-(|γ| * discountPartialSum φ k n * ‖c‖))
        = ∫ _ω, Real.exp (-(|γ| * discountPartialSum φ k n * ‖c‖)) ∂trajMeasure P x V := by simp
      _ ≤ ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
          integral_mono (integrable_const _) hint fun ω ↦ Real.exp_le_exp.mpr (by
            have h1 : -(|γ| * |Yn ω|) ≤ γ * Yn ω := neg_le_of_abs_le (by rw [abs_mul])
            have h2 : |γ| * |Yn ω| ≤ |γ| * (discountPartialSum φ k n * ‖c‖) :=
              mul_le_mul_of_nonneg_left (hYn_bd ω) (abs_nonneg γ)
            linarith [show |γ| * (discountPartialSum φ k n * ‖c‖) =
              |γ| * discountPartialSum φ k n * ‖c‖ by ring])
  have hZ_high : ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V ≤
      Real.exp (|γ| * discountPartialSum φ k n * ‖c‖) := by
    calc
      ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V
        ≤ ∫ _ω, Real.exp (|γ| * discountPartialSum φ k n * ‖c‖) ∂trajMeasure P x V :=
          integral_mono hint (integrable_const _) fun ω ↦ Real.exp_le_exp.mpr (by
            have h1 : γ * Yn ω ≤ |γ| * |Yn ω| := (le_abs_self _).trans_eq (abs_mul _ _)
            have h2 : |γ| * |Yn ω| ≤ |γ| * (discountPartialSum φ k n * ‖c‖) :=
              mul_le_mul_of_nonneg_left (hYn_bd ω) (abs_nonneg γ)
            linarith [show |γ| * (discountPartialSum φ k n * ‖c‖) =
              |γ| * discountPartialSum φ k n * ‖c‖ by ring])
      _ = Real.exp (|γ| * discountPartialSum φ k n * ‖c‖) := by simp
  have hZ_pos : 0 < ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
    lt_of_lt_of_le (Real.exp_pos _) hZ_low
  have hlog_abs : |Real.log (∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V)| ≤
      |γ| * discountPartialSum φ k n * ‖c‖ := by
    rw [abs_le]
    constructor
    · have h1 := Real.log_le_log (Real.exp_pos _) hZ_low; rwa [Real.log_exp] at h1
    · have h1 := Real.log_le_log hZ_pos hZ_high; rwa [Real.log_exp] at h1
  rw [abs_mul, abs_inv, abs_mul, abs_of_pos hsum_pos]
  have hγ_pos : 0 < |γ| := abs_pos.mpr hγ
  have h1 := mul_le_mul_of_nonneg_left hlog_abs
    (inv_nonneg.mpr (mul_nonneg hγ_pos.le hsum_pos.le))
  have h2 : (|γ| * discountPartialSum φ k n)⁻¹ * (|γ| * discountPartialSum φ k n * ‖c‖) = ‖c‖ := by
    field_simp [hγ_pos.ne', hsum_pos.ne']
  linarith

private lemma riskDiscountedValue_bddAbove_local {E U : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [TopologicalSpace U] [MeasurableSpace U]
    [OpensMeasurableSpace (E × U)] (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    {γ : ℝ} (hγ : γ ≠ 0) (k : ℕ) (x : E) :
    BddAbove (Set.range fun V : AdmissibleStrategy E U ↦ riskDiscountedReward P φ c γ k x V) := by
  refine ⟨‖c‖, ?_⟩
  rintro _ ⟨V, rfl⟩
  dsimp only
  rw [riskDiscountedReward_def]
  have hev : ∀ᶠ n : ℕ in atTop,
      (γ * discountPartialSum φ k n)⁻¹ *
        Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
          ∂trajMeasure P x V) ≤ ‖c‖ :=
    eventually_atTop.mpr ⟨1, fun n hn ↦
      (abs_le.mp (abs_normalized_riskDiscount_le_local P hφ c hγ k x V hn)).2⟩
  have hlow : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
      (γ * discountPartialSum φ k n)⁻¹ *
        Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
          ∂trajMeasure P x V)) :=
    ⟨-‖c‖, eventually_atTop.mpr ⟨1, fun n hn ↦
      (abs_le.mp (abs_normalized_riskDiscount_le_local P hφ c hγ k x V hn)).1⟩⟩
  exact liminf_le_of_le hlow fun b hb ↦ by
    obtain ⟨n, hbn, hnc⟩ := (hb.and hev).exists
    linarith

private lemma stationary_riskDiscountedReward_close_of_satisfiesA3 {E U : Type*}
    [MetricSpace E] [CompleteSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSingletonClass E] [Nonempty E]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    [OpensMeasurableSpace (E × U)] [MeasurableEq U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {η : Measure E} {p : (E × U) → E → ℝ} {M : ℝ} (hA3 : SatisfiesA3 P η p M)
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (u : C(E, U)) (k : ℕ) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ γ : ℝ, -δ < γ → γ < 0 →
        avgReward P c x (AdmissibleStrategy.ofStationary u u.continuous.measurable) - ε ≤
          riskDiscountedReward P φ c γ k x
            (AdmissibleStrategy.ofStationary u u.continuous.measurable)) ∧
      (∀ γ : ℝ, 0 < γ → γ < δ →
        riskDiscountedReward P φ c γ k x
            (AdmissibleStrategy.ofStationary u u.continuous.measurable) ≤
          avgReward P c x (AdmissibleStrategy.ofStationary u u.continuous.measurable) + ε) := by
  have := hA3.isProb
  let K : Kernel E E := Kernel.comap P (fun y ↦ (y, u y))
    (measurable_id.prodMk u.continuous.measurable)
  have hK_eq : ∀ y : E, K y = P (y, u y) := fun y ↦ Kernel.comap_apply _ _ y
  have hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun y ↦ ∫ z, g z ∂K y) := by
    intro g
    have heq : (fun y ↦ ∫ z, g z ∂K y) = fun y ↦ ∫ z, g z ∂P (y, u y) := by
      ext y; rw [hK_eq]
    rw [heq]
    exact (hA3.satisfiesA2 g).comp (continuous_id.prodMk u.continuous)
  have hD1 : SatisfiesD1 K ⟨η, hA3.isProb⟩ (fun y z ↦ p (y, u y) z) M :=
    { M_pos := hA3.M_pos
      measurable_p := hA3.measurable_density.comp
        (((measurable_id.prodMk u.continuous.measurable).comp measurable_fst).prodMk
          measurable_snd)
      continuous_p_left := fun z ↦
        (hA3.continuous_density z).comp (continuous_id.prodMk u.continuous)
      lower_bound := fun y z ↦ by
        rw [← one_div]
        exact hA3.density_lower (y, u y) z
      upper_bound := fun y z ↦ hA3.density_upper (y, u y) z
      kernel_eq := fun y B hB ↦ by
        rw [hK_eq, hA3.kernel_eq (y, u y) B hB,
          ← integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun z ↦ (div_nonneg zero_le_one hA3.M_pos.le).trans
              (hA3.density_lower (y, u y) z))
            ((hA3.measurable_density.comp
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)]
        rfl }
  obtain ⟨μ_inv, hμ_inv, hμ_uniq, hμ_avg⟩ := exists_unique_invariant_of_satisfiesA3 hA3 u x
  let cu : E →ᵇ ℝ :=
    { toFun := fun y ↦ c (y, u y)
      continuous_toFun := c.continuous.comp (continuous_id.prodMk u.continuous)
      map_bounded' := ⟨2 * ‖c‖, fun y₁ y₂ ↦ by
        have h1 := c.norm_coe_le_norm (y₁, u y₁)
        have h2 := c.norm_coe_le_norm (y₂, u y₂)
        rw [Real.norm_eq_abs] at h1 h2
        rw [Real.dist_eq]
        linarith [abs_sub (c (y₁, u y₁)) (c (y₂, u y₂))]⟩ }
  let lam_u : ℝ := avgReward P c x (AdmissibleStrategy.ofStationary u u.continuous.measurable)
  have hlam_eq : ∫ y, cu y ∂(μ_inv : Measure E) = lam_u := hμ_avg c
  let C_ε : Set (ProbabilityMeasure E) :=
    {ν : ProbabilityMeasure E | ε ≤ |∫ y, cu y ∂(ν : Measure E) - lam_u|}
  have hC_closed : IsClosed C_ε :=
    isClosed_le continuous_const
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction cu).sub
        continuous_const).abs
  have hC_meas : MeasurableSet C_ε :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        ((measurable_integral_boundedContinuousFunction cu).sub measurable_const))
  have he_ex : ∃ e : ℝ, 0 < e ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ {n : ℕ} (hn : 1 ≤ n), N ≤ n →
      ((discountedEmpiricalLaw P hφ k hn x
        (AdmissibleStrategy.ofStationary u u.continuous.measurable) :
        Measure (ProbabilityMeasure E)) C_ε).toReal ≤ Real.exp (-discountPartialSum φ k n * e) := by
    rcases C_ε.eq_empty_or_nonempty with hC_emp | hC_ne
    · refine ⟨1, zero_lt_one, 1, le_rfl, fun hn _ ↦ ?_⟩
      rw [hC_emp, measure_empty, ENNReal.toReal_zero]
      positivity
    · have hμ_not_mem : μ_inv ∉ C_ε := by
        simp only [C_ε, Set.mem_ofPred_eq, hlam_eq, sub_self, abs_zero, not_le]
        exact hε
      obtain ⟨q, hq_pos, hdisj⟩ := alem3_of_satisfiesD1 K hFeller hD1 μ_inv hμ_uniq hC_ne hC_closed
        hμ_not_mem
      obtain ⟨N, hN_ge, hN⟩ := athm1_closed u u.continuous.measurable K hK_eq hFeller hD1
        hφ k hC_closed hC_meas hdisj x
      exact ⟨q, hq_pos, N, hN_ge, hN⟩
  obtain ⟨e, he_pos, N₀, hN₀_ge, hN₀⟩ := he_ex
  let B_c : ℝ := 2 * (‖c‖ + 1)
  have hBc_pos : 0 < B_c := by dsimp only [B_c]; linarith [norm_nonneg c]
  let δ : ℝ := e / B_c
  have hδ_pos : 0 < δ := div_pos he_pos hBc_pos
  have h_iiin : ∀ {γ : ℝ}, γ ≠ 0 → |γ| < δ → ∀ {n : ℕ} (hn : 1 ≤ n), N₀ ≤ n →
      ∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
        ∂trajMeasure P x (AdmissibleStrategy.ofStationary u u.continuous.measurable) ≤
      2 * Real.exp (γ * discountPartialSum φ k n * lam_u +
        |γ| * discountPartialSum φ k n * ε) := by
    intro γ hγ hγ_lt n hn hNn
    have hsum_pos := hφ.partialSum_pos k hn
    let μ := trajMeasure P x (AdmissibleStrategy.ofStationary u u.continuous.measurable)
    let S_emp := discountedEmpiricalMeasure (E := E) (U := U) hφ k hn
    let A_n : Set (ℕ → E × U) := S_emp ⁻¹' C_ε
    have hAn_meas : MeasurableSet A_n :=
      (measurable_discountedEmpiricalMeasure hφ k hn) hC_meas
    let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, φ (k + j) * (c (ω j) - lam_u)
    have hYn_meas : Measurable Yn :=
      Finset.measurable_sum (Finset.range n) fun j _ ↦
        ((c.continuous.measurable.comp (measurable_pi_apply j)).sub measurable_const).const_mul _
    have hlam_bd : |lam_u| ≤ ‖c‖ := by
      have h1 := abs_integral_le_integral_abs (μ := (μ_inv : Measure E)) (f := cu)
      rw [hlam_eq] at h1
      exact h1.trans ((integral_mono (cu.integrable _).abs (integrable_const ‖c‖)
        fun y ↦ c.norm_coe_le_norm (y, u y)).trans (by simp))
    have hYn_bd : ∀ ω, |Yn ω| ≤ discountPartialSum φ k n * B_c := by
      intro ω
      calc
        |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * (c (ω j) - lam_u)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range n, φ (k + j) * B_c :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (hφ.nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (hφ.nonneg _)
            have h1 := abs_sub (c (ω j)) lam_u
            have h2 := c.norm_coe_le_norm (ω j)
            rw [Real.norm_eq_abs] at h2
            dsimp only [B_c]; linarith
        _ = discountPartialSum φ k n * B_c := by
            rw [← Finset.sum_mul, sum_range_discount_eq]
    have hint_expYn : Integrable (fun ω : ℕ → E × U ↦ Real.exp (γ * Yn ω)) μ :=
      Integrable.of_bound
        (Real.continuous_exp.measurable.comp (hYn_meas.const_mul γ)).aestronglyMeasurable
        (Real.exp (|γ| * (discountPartialSum φ k n * B_c)))
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hYn_bd ω) (abs_nonneg _))
    have hsplit := integral_add_compl (μ := μ) hAn_meas hint_expYn
    have hon_An : ∫ ω in A_n, Real.exp (γ * Yn ω) ∂μ ≤ 1 := by
      have hμAn : μ.real A_n ≤ Real.exp (-discountPartialSum φ k n * e) := by
        have h1 := hN₀ hn hNn
        rw [discountedEmpiricalLaw_def] at h1
        rw [ProbabilityMeasure.toMeasure_map,
          Measure.map_apply (measurable_discountedEmpiricalMeasure hφ k hn) hC_meas] at h1
        exact h1
      calc
        ∫ ω in A_n, Real.exp (γ * Yn ω) ∂μ
          ≤ ∫ _ω in A_n, Real.exp (|γ| * (discountPartialSum φ k n * B_c)) ∂μ :=
            setIntegral_mono_on hint_expYn.integrableOn
              (integrable_const _).integrableOn hAn_meas fun ω _ ↦ by
              refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hYn_bd ω) (abs_nonneg _)
        _ = μ.real A_n * Real.exp (|γ| * (discountPartialSum φ k n * B_c)) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ Real.exp (-discountPartialSum φ k n * e) *
              Real.exp (|γ| * (discountPartialSum φ k n * B_c)) :=
            mul_le_mul_of_nonneg_right hμAn (Real.exp_pos _).le
        _ = Real.exp (discountPartialSum φ k n * (|γ| * B_c - e)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 0 := by
            refine Real.exp_le_exp.mpr ?_
            have hγBc : |γ| * B_c < e := (lt_div_iff₀ hBc_pos).mp hγ_lt
            exact mul_nonpos_of_nonneg_of_nonpos hsum_pos.le (by linarith)
        _ = 1 := Real.exp_zero
    have hon_Anc : ∫ ω in A_nᶜ, Real.exp (γ * Yn ω) ∂μ ≤
        Real.exp (|γ| * discountPartialSum φ k n * ε) := by
      have hae_act : ∀ᵐ ω ∂μ, ∀ j : ℕ, (ω j).2 = u (ω j).1 :=
        ae_all_iff.mpr fun j ↦ trajMeasure_ae_ofMarkov P x 0 (fun _ ↦ u)
          (fun _ ↦ u.continuous.measurable) j
      have hae_bd : ∀ᵐ ω ∂(μ.restrict A_nᶜ),
          Real.exp (γ * Yn ω) ≤ Real.exp (|γ| * discountPartialSum φ k n * ε) := by
        rw [ae_restrict_iff' hAn_meas.compl]
        filter_upwards [hae_act] with ω hact hω_not_An
        have hnotC : S_emp ω ∉ C_ε := hω_not_An
        simp only [C_ε, Set.mem_ofPred_eq, not_le] at hnotC
        rw [integral_discountedEmpiricalMeasure hφ k hn ω] at hnotC
        have hYn_eq : Yn ω = discountPartialSum φ k n *
            ((discountPartialSum φ k n)⁻¹ * ∑ j ∈ Finset.range n, φ (k + j) * cu (ω j).1 -
              lam_u) := by
          dsimp only [Yn, cu, BoundedContinuousFunction.coe_mk]
          have hsum_c : ∑ j ∈ Finset.range n, φ (k + j) * (c (ω j) - lam_u) =
              (∑ j ∈ Finset.range n, φ (k + j) * c ((ω j).1, u (ω j).1)) -
                discountPartialSum φ k n * lam_u := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_range_discount_eq]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hq : ω j = ((ω j).1, u (ω j).1) := Prod.ext rfl (hact j)
            rw [hq]
          rw [hsum_c, mul_sub]
          congr 1
          field_simp [hsum_pos.ne']
        have hYn_abs : |Yn ω| ≤ discountPartialSum φ k n * ε := by
          rw [hYn_eq, abs_mul, abs_of_pos hsum_pos]
          exact mul_le_mul_of_nonneg_left hnotC.le hsum_pos.le
        refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
        rw [abs_mul]
        calc
          |γ| * |Yn ω| ≤ |γ| * (discountPartialSum φ k n * ε) :=
            mul_le_mul_of_nonneg_left hYn_abs (abs_nonneg _)
          _ = |γ| * discountPartialSum φ k n * ε := by ring
      calc
        ∫ ω in A_nᶜ, Real.exp (γ * Yn ω) ∂μ
          ≤ ∫ _ω in A_nᶜ, Real.exp (|γ| * discountPartialSum φ k n * ε) ∂μ :=
            setIntegral_mono_ae_restrict hint_expYn.integrableOn
              (integrable_const _).integrableOn hae_bd
        _ = μ.real A_nᶜ * Real.exp (|γ| * discountPartialSum φ k n * ε) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * Real.exp (|γ| * discountPartialSum φ k n * ε) :=
            mul_le_mul_of_nonneg_right
              ((measureReal_mono (Set.subset_univ _)).trans_eq (by simp))
              (Real.exp_pos _).le
        _ = Real.exp (|γ| * discountPartialSum φ k n * ε) := one_mul _
    have hint_Yn_le : ∫ ω, Real.exp (γ * Yn ω) ∂μ ≤
        2 * Real.exp (|γ| * discountPartialSum φ k n * ε) := by
      have h1 : (1 : ℝ) ≤ Real.exp (|γ| * discountPartialSum φ k n * ε) :=
        Real.one_le_exp (by positivity)
      linarith
    have hshift_eq :
        ∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)) ∂μ =
          Real.exp (γ * discountPartialSum φ k n * lam_u) * ∫ ω, Real.exp (γ * Yn ω) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [← Real.exp_add]
      congr 1
      dsimp only [Yn]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_range_discount_eq]
      ring
    rw [hshift_eq]
    calc
      Real.exp (γ * discountPartialSum φ k n * lam_u) * ∫ ω, Real.exp (γ * Yn ω) ∂μ
        ≤ Real.exp (γ * discountPartialSum φ k n * lam_u) *
            (2 * Real.exp (|γ| * discountPartialSum φ k n * ε)) :=
          mul_le_mul_of_nonneg_left hint_Yn_le (Real.exp_pos _).le
      _ = 2 * Real.exp (γ * discountPartialSum φ k n * lam_u +
            |γ| * discountPartialSum φ k n * ε) := by
          rw [mul_left_comm, ← Real.exp_add]
  refine ⟨δ, hδ_pos, ?_, ?_⟩
  · intro γ hγ_gt hγ_lt
    have hγ_ne : γ ≠ 0 := hγ_lt.ne
    have hγ_abs : |γ| < δ := abs_lt.mpr ⟨hγ_gt, by linarith⟩
    rw [riskDiscountedReward_def]
    have h_ev : ∀ᶠ n : ℕ in atTop,
        lam_u - ε - (Real.log 2) * (|γ| * discountPartialSum φ k n)⁻¹ ≤
          (γ * discountPartialSum φ k n)⁻¹ *
            Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
              ∂trajMeasure P x (AdmissibleStrategy.ofStationary u u.continuous.measurable)) := by
      refine eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
      have hsum_pos := hφ.partialSum_pos k hn1
      have h_int := h_iiin hγ_ne hγ_abs hn1 ((le_max_left N₀ 1).trans hn)
      have hZ_pos : 0 < ∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
          ∂trajMeasure P x (AdmissibleStrategy.ofStationary u u.continuous.measurable) :=
        integral_exp_sum_pos_local P hφ c γ k n x _
      have hlog_le := Real.log_le_log hZ_pos h_int
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog_le
      have hγ_neg_inv : (γ * discountPartialSum φ k n)⁻¹ < 0 :=
        inv_lt_zero.mpr (mul_neg_of_neg_of_pos hγ_lt hsum_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog_le
        (by linarith : 0 ≤ -(γ * discountPartialSum φ k n)⁻¹)
      have habs_γ : |γ| = -γ := abs_of_neg hγ_lt
      have halg : -(γ * discountPartialSum φ k n)⁻¹ *
          (Real.log 2 + (γ * discountPartialSum φ k n * lam_u +
            |γ| * discountPartialSum φ k n * ε)) =
          -(lam_u - ε - (Real.log 2) * (|γ| * discountPartialSum φ k n)⁻¹) := by
        rw [habs_γ]
        field_simp [hγ_ne, hsum_pos.ne']
        ring
      linarith
    have h_lim_lhs : Tendsto (fun n : ℕ ↦
        lam_u - ε - (Real.log 2) * (|γ| * discountPartialSum φ k n)⁻¹)
        atTop (𝓝 (lam_u - ε)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (|γ| * discountPartialSum φ k n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((hφ.tendsto_partialSum_atTop k).const_mul_atTop (abs_pos.mpr hγ_ne))
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul h1)
    have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
        (γ * discountPartialSum φ k n)⁻¹ *
          Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
            ∂trajMeasure P x (AdmissibleStrategy.ofStationary u u.continuous.measurable))) := by
      refine ⟨‖c‖, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
      exact (abs_le.mp (abs_normalized_riskDiscount_le_local P hφ c hγ_ne k x _ hn)).2
    rw [← h_lim_lhs.liminf_eq]
    exact liminf_le_liminf h_ev h_lim_lhs.isBoundedUnder_ge hbdd_above.isCoboundedUnder_ge
  · intro γ hγ_gt hγ_lt
    have hγ_ne : γ ≠ 0 := hγ_gt.ne'
    have hγ_abs : |γ| < δ := by rwa [abs_of_pos hγ_gt]
    rw [riskDiscountedReward_def]
    have h_ev : ∀ᶠ n : ℕ in atTop,
        (γ * discountPartialSum φ k n)⁻¹ *
          Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
            ∂trajMeasure P x (AdmissibleStrategy.ofStationary u u.continuous.measurable)) ≤
        lam_u + ε + (Real.log 2) * (γ * discountPartialSum φ k n)⁻¹ := by
      refine eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
      have hsum_pos := hφ.partialSum_pos k hn1
      have h_int := h_iiin hγ_ne hγ_abs hn1 ((le_max_left N₀ 1).trans hn)
      have hZ_pos : 0 < ∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
          ∂trajMeasure P x (AdmissibleStrategy.ofStationary u u.continuous.measurable) :=
        integral_exp_sum_pos_local P hφ c γ k n x _
      have hlog_le := Real.log_le_log hZ_pos h_int
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le
        (inv_nonneg.mpr (mul_pos hγ_gt hsum_pos).le)
      have habs_γ : |γ| = γ := abs_of_pos hγ_gt
      have halg : (γ * discountPartialSum φ k n)⁻¹ *
          (Real.log 2 + (γ * discountPartialSum φ k n * lam_u +
            |γ| * discountPartialSum φ k n * ε)) =
          lam_u + ε + (Real.log 2) * (γ * discountPartialSum φ k n)⁻¹ := by
        rw [habs_γ]
        field_simp [hγ_ne, hsum_pos.ne']
        ring
      linarith
    have h_lim_rhs : Tendsto (fun n : ℕ ↦
        lam_u + ε + (Real.log 2) * (γ * discountPartialSum φ k n)⁻¹)
        atTop (𝓝 (lam_u + ε)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (γ * discountPartialSum φ k n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((hφ.tendsto_partialSum_atTop k).const_mul_atTop hγ_gt)
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
    have hbdd_below : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
        (γ * discountPartialSum φ k n)⁻¹ *
          Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
            ∂trajMeasure P x (AdmissibleStrategy.ofStationary u u.continuous.measurable))) := by
      refine ⟨-‖c‖, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
      exact (abs_le.mp (abs_normalized_riskDiscount_le_local P hφ c hγ_ne k x _ hn)).1
    rw [← h_lim_rhs.liminf_eq]
    exact liminf_le_liminf h_ev hbdd_below h_lim_rhs.isBoundedUnder_le.isCoboundedUnder_ge

/-- **Theorem 5** (`Ge.tex`, `\label{thm5}`, lines 709–749): Under `(A.3)` and
`[TietzeExtension U]`,
1. $\lim_{\gamma \to 0^-} v^{\gamma, g}(k, x) = \lambda$,
2. for every $\varepsilon > 0$, there exists a continuous stationary Markov control $u \in C(E, U)$
   and $\delta > 0$ such that $u$ is $\varepsilon$-optimal for $I_{k, x}^{\gamma, g}$ whenever
   $-\delta < \gamma < 0$, and
3. for every $u \in C(E, U)$,
   $\lim_{\gamma \to 0^+} I_{k, x}^{\gamma, g}(u) = \lim_{\gamma \to 0^+} I_x^\gamma(u) =
   \lambda^u$. -/
theorem thm5 {E : Type u} {U : Type v}
    [MetricSpace E] [CompleteSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSingletonClass E] [Nonempty E]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    [OpensMeasurableSpace (E × U)] [MeasurableEq U] [TietzeExtension.{u, v} U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {η : Measure E} {p : (E × U) → E → ℝ} {M : ℝ} (hA3 : SatisfiesA3 P η p M)
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (k : ℕ) (x : E) :
    Tendsto (fun γ : ℝ ↦ riskDiscountedValue P φ c γ k x) (𝓝[<] 0) (𝓝 (avgValue P c x)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (u : C(E, U)) (δ : ℝ), 0 < δ ∧
      ∀ γ : ℝ, -δ < γ → γ < 0 →
        riskDiscountedValue P φ c γ k x - ε ≤
          riskDiscountedReward P φ c γ k x
            (AdmissibleStrategy.ofStationary u u.continuous.measurable)) ∧
    (∀ u : C(E, U),
      Tendsto (fun γ : ℝ ↦
        riskDiscountedReward P φ c γ k x
          (AdmissibleStrategy.ofStationary u u.continuous.measurable))
        (𝓝[>] 0)
        (𝓝 (avgReward P c x (AdmissibleStrategy.ofStationary u u.continuous.measurable))) ∧
      Tendsto (fun γ : ℝ ↦
        riskReward P c γ x (AdmissibleStrategy.ofStationary u u.continuous.measurable))
        (𝓝[>] 0)
        (𝓝 (avgReward P c x (AdmissibleStrategy.ofStationary u u.continuous.measurable)))) := by
  have : Nonempty C(E, U) := ⟨ContinuousMap.const E (Classical.arbitrary U)⟩
  have := hA3.isProb
  have hA1 := hA3.satisfiesA1
  have hA2 := hA3.satisfiesA2
  have hB1U := SatisfiesA3.satisfiesB1Uniform_sq hA3
  have h_near : ∀ ε : ℝ, 0 < ε → ∃ (u : C(E, U)) (δ : ℝ), 0 < δ ∧
      ∀ γ : ℝ, -δ < γ → γ < 0 →
        avgValue P c x - ε ≤
          riskDiscountedReward P φ c γ k x
            (AdmissibleStrategy.ofStationary u u.continuous.measurable) := by
    intro ε hε
    have hprop1 := prop1 hA3 c x
    have hlt : avgValue P c x - ε / 2 <
        ⨆ u : C(E, U),
          avgReward P c x (AdmissibleStrategy.ofStationary u u.continuous.measurable) := by
      rw [← hprop1]; linarith
    obtain ⟨u, hu_gt⟩ := exists_lt_of_lt_ciSup hlt
    obtain ⟨δ, hδ_pos, hneg_close, _⟩ :=
      stationary_riskDiscountedReward_close_of_satisfiesA3 hA3 hφ c u k x (half_pos hε)
    refine ⟨u, δ, hδ_pos, fun γ hγ_gt hγ_lt ↦ ?_⟩
    have h1 := hneg_close γ hγ_gt hγ_lt
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨u, δ, hδ_pos, hu_bound⟩ := h_near (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun {γ} hγ_lt hdist ↦ ?_⟩
    have hγ_gt : -δ < γ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hγ_lt] at hdist
      linarith
    have hγ_pos : 0 < -γ := neg_pos.mpr hγ_lt
    have hcr := crineq hA1 hA2 hφ c hγ_pos k x
    rw [neg_neg] at hcr
    have hlow : avgValue P c x - ε / 2 ≤ riskDiscountedValue P φ c γ k x :=
      (hu_bound γ hγ_gt hγ_lt).trans
        (le_ciSup (riskDiscountedValue_bddAbove_local P hφ c hγ_lt.ne k x)
          (AdmissibleStrategy.ofStationary u u.continuous.measurable))
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hcr.1]
  · intro ε hε
    obtain ⟨u, δ, hδ_pos, hu_bound⟩ := h_near ε hε
    refine ⟨u, δ, hδ_pos, fun γ hγ_gt hγ_lt ↦ ?_⟩
    have hγ_pos : 0 < -γ := neg_pos.mpr hγ_lt
    have hcr := crineq hA1 hA2 hφ c hγ_pos k x
    rw [neg_neg] at hcr
    linarith [hu_bound γ hγ_gt hγ_lt, hcr.1]
  · intro u
    let lam_u := avgReward P c x (AdmissibleStrategy.ofStationary u u.continuous.measurable)
    constructor
    · rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, _, hpos_close⟩ :=
        stationary_riskDiscountedReward_close_of_satisfiesA3 hA3 hφ c u k x (half_pos hε)
      refine ⟨δ, hδ_pos, fun {γ} hγ_gt hdist ↦ ?_⟩
      have hγ_lt : γ < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hγ_gt] at hdist
        exact hdist
      have hcor4 := cor4 hA1 hφ c u u.continuous.measurable k x
      have hii := iiwi (P := P) hφ c hγ_gt k x
        (AdmissibleStrategy.ofStationary u u.continuous.measurable)
      have hup := hpos_close γ hγ_gt hγ_lt
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hii.2]
    · rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, _, hpos_close⟩ :=
        stationary_riskDiscountedReward_close_of_satisfiesA3 (P := P) hA3
          isGeneralDiscount_const_one c u 0 x (half_pos hε)
      refine ⟨δ, hδ_pos, fun {γ} hγ_gt hdist ↦ ?_⟩
      have hγ_lt : γ < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hγ_gt] at hdist
        exact hdist
      have hlow := (iiwi (P := P) isGeneralDiscount_const_one c hγ_gt 0 x
        (AdmissibleStrategy.ofStationary u u.continuous.measurable)).2
      have hup := hpos_close γ hγ_gt hγ_lt
      change avgReward P c x (AdmissibleStrategy.ofStationary u u.continuous.measurable) ≤
        riskReward P c γ x (AdmissibleStrategy.ofStationary u u.continuous.measurable) at hlow
      change riskReward P c γ x (AdmissibleStrategy.ofStationary u u.continuous.measurable) ≤
        avgReward P c x (AdmissibleStrategy.ofStationary u u.continuous.measurable) + ε / 2 at hup
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith

end VanishingRiskAsymptotics

end Papers.arxiv_2306_14224
