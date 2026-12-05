module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Papers.arxiv_2302_00760.SRWCoupling

import PaperLib.Probability.Concentration.BoundedLil
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Defs.Filter
import TauCeti.Probability.Cdf

/-!
# Biased Absolute-Value, Unbiased Recurrence, and Non-Improvability Remarks for `lem:SRW-coupling`

Formalizes the two remarks following Lemma `\ref{lem:SRW-coupling}` (`permuted-RW-20.tex`,
Section 5.2, lines 771–778):
1. For biased nearest-neighbor walks (`p_neg ≠ p_pos`), the SLLN gives a coupling with
   `|X'_t| - |X_t| ≥ √t / (log t)^C` eventually almost surely; whereas for unbiased walks
   (`p_pos = p_neg`), `X'_t = 0` infinitely often almost surely in any coupling.
2. In any coupling of two copies of a non-trivial nearest-neighbor random walk, the separation rate
   `√t / (log t)^C` cannot be improved to `c √t` for any `c > 0`.

## Main declarations

* `Papers.arxiv_2302_00760.nnWalkMeasure_ae_tendsto_div`,
  `Papers.arxiv_2302_00760.lem_srw_coupling_biased_abs`,
  `Papers.arxiv_2302_00760.nnWalkMeasure_ae_frequently_eq_zero_of_eq`,
  `Papers.arxiv_2302_00760.ae_frequently_eq_zero_of_eq`.
* `Papers.arxiv_2302_00760.pos_measure_frequently_sub_lt_sqrt`,
  `Papers.arxiv_2302_00760.not_improvable_to_sqrt`.

## Source correspondence

* `permuted-RW-20.tex` Section 5.2 (lines 771–778).

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2302_00760

section RemarksBiasedAndUnbiased

private lemma msTendstoDiv (a : ℝ) :
    MeasurableSet {x : ℕ → ℤ | Tendsto (fun t : ℕ ↦ (x t : ℝ) / t) atTop (𝓝 a)} := by
  rw [show {x : ℕ → ℤ | Tendsto (fun t : ℕ ↦ (x t : ℝ) / t) atTop (𝓝 a)} = ⋂ k : ℕ, ⋃ N : ℕ,
      ⋂ t : ℕ, ⋂ (_ : N ≤ t),
        (fun x : ℕ → ℤ ↦ dist ((x t : ℝ) / t) a) ⁻¹' Set.Iio (1 / ((k : ℝ) + 1)) from by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_Iio, Metric.tendsto_atTop]
    exact ⟨fun h k ↦ h _ (by positivity), fun h ε hε ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt hε
      let ⟨N, hN⟩ := h k; ⟨N, fun t ht ↦ lt_trans (hN t ht) (by simpa using hk)⟩⟩]
  exact .iInter fun _ ↦ .iUnion fun _ ↦ .iInter fun t ↦ .iInter fun _ ↦
    measurableSet_Iio.preimage ((measurable_of_countable (fun z : ℤ ↦ dist ((z : ℝ) / t) a)).comp
      (measurable_pi_apply t))

private lemma msFreqZero : MeasurableSet {x : ℕ → ℤ | ∃ᶠ t : ℕ in atTop, x t = 0} := by
  rw [show {x : ℕ → ℤ | ∃ᶠ t : ℕ in atTop, x t = 0} =
      ⋂ N : ℕ, ⋃ t : ℕ, ⋃ (_ : N ≤ t), (fun x : ℕ → ℤ ↦ x t) ⁻¹' {0} by
    ext x; simp [Filter.frequently_atTop]]
  exact .iInter fun _ ↦ .iUnion fun t ↦ .iUnion fun _ ↦
    (measurableSet_singleton (0 : ℤ)).preimage (measurable_pi_apply t)

/-- Strong law of large numbers for the nearest-neighbor random walk on `ℤ`: almost surely
`x t / t → p_pos - p_neg`. -/
theorem nnWalkMeasure_ae_tendsto_div (p_neg p_zero p_pos : ℝ)
    (hneg : 0 < p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 < p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (x₀ : ℤ) :
    ∀ᵐ x ∂nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀,
      Tendsto (fun t : ℕ ↦ (x t : ℝ) / t) atTop (𝓝 (p_pos - p_neg)) := by
  let μs := (nnStepPMF p_neg p_zero p_pos hneg.le hzero hpos.le hsum).toMeasure
  let P : Measure (ℕ → ℤ) := Measure.infinitePi fun _ : ℕ ↦ μs
  let Φ : (ℕ → ℤ) → (ℕ → ℤ) := fun ξ t ↦ x₀ + ∑ j ∈ range t, ξ j
  have hΦ : Measurable Φ := Measurable.of_eval fun _ ↦
    measurable_const.add (measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  rw [← infinitePi_nnStep_map_walk p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀,
    ae_map_iff hΦ.aemeasurable (msTendstoDiv (p_pos - p_neg))]
  let Z : ℕ → (ℕ → ℤ) → ℝ := fun j ξ ↦ (ξ j : ℝ) - (p_pos - p_neg)
  have hZ_m : ∀ j, AEMeasurable (Z j) P := fun j ↦
    ((Measurable.of_discrete.comp (measurable_pi_apply j)).sub measurable_const).aemeasurable
  have hZ_ind : iIndepFun Z P := (iIndepFun_infinitePi fun _ ↦ measurable_id).comp
    (fun _ (z : ℤ) ↦ (z : ℝ) - (p_pos - p_neg)) (fun _ ↦ measurable_of_countable _)
  have hZ_mean : ∀ j, ∫ ξ, Z j ξ ∂P = 0 := fun j ↦ by
    have him := integral_map (μ := P) (φ := fun ξ : ℕ → ℤ ↦ ξ j)
      (measurable_pi_apply j).aemeasurable
      (measurable_of_countable (fun z : ℤ ↦ (z : ℝ) - (p_pos - p_neg))).aestronglyMeasurable
    change ∫ ξ, (fun z : ℤ ↦ (z : ℝ) - (p_pos - p_neg)) (ξ j) ∂P = 0
    rw [← him, (measurePreserving_eval_infinitePi _ j).map_eq, integral_nnStepPMF]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
    linear_combination -(p_pos - p_neg) * hsum
  have hZ_bd : ∀ j, ∀ᵐ ξ ∂P, |Z j ξ| ≤ 2 := fun j ↦ by
    filter_upwards [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μs) j
      ).quasiMeasurePreserving.ae (nnStep_ae_mem hneg.le hzero hpos.le hsum)] with ξ hξ
    simp only [Function.eval, Set.mem_insert_iff, Set.mem_singleton_iff] at hξ
    have h1 : |(ξ j : ℝ)| ≤ 1 := by rcases hξ with h | h | h <;> rw [h] <;> norm_num
    exact (abs_sub _ _).trans (by linarith [abs_le.mpr (⟨by linarith, by linarith⟩ :
      -1 ≤ p_pos - p_neg ∧ p_pos - p_neg ≤ 1)])
  filter_upwards [hZ_ind.ae_tendsto_sum_range_div_atTop_of_abs_le hZ_m hZ_mean hZ_bd] with ξ hξ
  have hx0 : Tendsto (fun t : ℕ ↦ (x₀ : ℝ) / t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (x₀ : ℝ)
  refine (by simpa using (hx0.add tendsto_const_nhds).add hξ : Tendsto (fun t : ℕ ↦
    (x₀ : ℝ) / t + (p_pos - p_neg) + (∑ j ∈ range t, Z j ξ) / t) atTop
    (𝓝 (p_pos - p_neg))).congr' ((eventually_ge_atTop 1).mono fun t ht ↦ ?_)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  dsimp only [Φ, Z]; simp only [sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, Int.cast_add, Int.cast_sum]; field_simp [ht_pos.ne']; ring

/-- Biased absolute-value version of `lem_srw_coupling` (`permuted-RW-20.tex`, Remark at lines
771–773): when `p_neg ≠ p_pos`, there is a coupling `(X_t, X'_t)` of two copies of the walk and
`C > 0` such that almost surely `|X'_t| - |X_t| ≥ √t / (log t)^C` eventually. -/
theorem lem_srw_coupling_biased_abs.{u} (p_neg p_zero p_pos : ℝ)
    (hneg : 0 < p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 < p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (hne : p_neg ≠ p_pos) (x₀ : ℤ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X X' : Ω → ℕ → ℤ) (C : ℝ),
      0 < C ∧
      IsProcessCoupling P
        (nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀)
        (nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀) X X' ∧
      ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
        Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ C ≤ ((|X' ω t| - |X ω t| : ℤ) : ℝ) := by
  obtain ⟨Ω, instM, P, X, X', C, hC, hcp, hdiff⟩ :=
    lem_srw_coupling.{u} p_neg p_zero p_pos hneg hzero hpos hsum x₀
  obtain ⟨hP, hX, hX', hmapX, hmapX'⟩ := (isProcessCoupling_iff P _ _ X X').mp hcp
  have hm := msTendstoDiv (p_pos - p_neg)
  have htx := (ae_map_iff hX.aemeasurable hm).mp
    (hmapX.symm ▸ nnWalkMeasure_ae_tendsto_div p_neg p_zero p_pos hneg hzero hpos hsum x₀)
  have htx' := (ae_map_iff hX'.aemeasurable hm).mp
    (hmapX'.symm ▸ nnWalkMeasure_ae_tendsto_div p_neg p_zero p_pos hneg hzero hpos hsum x₀)
  have ev_sgn : ∀ (f : ℕ → ℤ) (a : ℝ), Tendsto (fun t : ℕ ↦ (f t : ℝ) / t) atTop (𝓝 a) →
      (0 < a → ∀ᶠ t : ℕ in atTop, 0 ≤ f t) ∧ (a < 0 → ∀ᶠ t : ℕ in atTop, f t ≤ 0) :=
    fun f a hf ↦ ⟨fun ha ↦ ((hf.eventually (Ici_mem_nhds ha)).and (eventually_ge_atTop 1)).mono
        fun t ⟨h1, h2⟩ ↦ by
          exact_mod_cast (by simpa using (le_div_iff₀ (Nat.cast_pos.mpr h2)).mp h1 : (0 : ℝ) ≤ f t),
      fun ha ↦ ((hf.eventually (Iic_mem_nhds ha)).and (eventually_ge_atTop 1)).mono
        fun t ⟨h1, h2⟩ ↦ by
          exact_mod_cast (by simpa using (div_le_iff₀ (Nat.cast_pos.mpr h2)).mp h1 : (f t : ℝ) ≤ 0)⟩
  rcases lt_or_gt_of_ne hne with hnp | hpn
  · refine ⟨Ω, instM, P, X, X', C, hC, hcp, ?_⟩
    filter_upwards [hdiff, htx, htx'] with ω hd hx hx'
    filter_upwards [hd, (ev_sgn _ _ hx).1 (sub_pos.mpr hnp),
      (ev_sgn _ _ hx').1 (sub_pos.mpr hnp)] with t hdt h1 h2
    rwa [abs_of_nonneg h1, abs_of_nonneg h2]
  · refine ⟨Ω, instM, P, X', X, C, hC,
      (isProcessCoupling_iff P _ _ X' X).mpr ⟨hP, hX', hX, hmapX', hmapX⟩, ?_⟩
    filter_upwards [hdiff, htx, htx'] with ω hd hx hx'
    filter_upwards [hd, (ev_sgn _ _ hx).2 (sub_neg.mpr hpn),
      (ev_sgn _ _ hx').2 (sub_neg.mpr hpn)] with t hdt h1 h2
    rw [abs_of_nonpos h1, abs_of_nonpos h2]; simpa [sub_eq_add_neg, add_comm] using hdt

private lemma nnWalk_BE {p_neg p_zero p_pos : ℝ}
    (hneg : 0 < p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 < p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (x₀ : ℤ) :
    let sd : ℝ := Real.sqrt (4 * p_neg * p_pos + p_zero * (p_neg + p_pos))
    0 < sd ∧ ∃ K_BE : ℝ, 0 ≤ K_BE ∧ ∀ (t : ℕ) (u : ℝ), 1 ≤ t →
      |(nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀).real
          {x : ℕ → ℤ | (x t : ℝ) ≤ u} -
        cdf (gaussianReal 0 1) ((u - x₀ - t * (p_pos - p_neg)) / (sd * Real.sqrt t))| ≤
      K_BE / Real.sqrt t := by
  intro sd
  let μr := (nnStepPMF p_neg p_zero p_pos hneg.le hzero hpos.le hsum).toMeasure.map
    (Int.cast : ℤ → ℝ)
  obtain ⟨_, hb, hmean, hvar, hv⟩ := nnStep_real_moments p_neg p_zero p_pos hneg hzero hpos hsum
  have hsd_eq : Real.sqrt Var[id; μr] = sd := by dsimp [sd]; rw [hvar]
  have hsd : 0 < sd := hsd_eq ▸ Real.sqrt_pos.mpr hv
  obtain ⟨K_BE, hK_BE, hBE⟩ := infinitePi_real_berry_esseen μr hb hv
  refine ⟨hsd, K_BE, hK_BE, fun t u ht1 ↦ ?_⟩
  let castSeq : (ℕ → ℤ) → (ℕ → ℝ) := fun ξ j ↦ (ξ j : ℝ)
  have hcast_m : Measurable castSeq :=
    measurable_pi_iff.mpr fun j ↦ Measurable.of_discrete.comp (measurable_pi_apply j)
  let Φ : (ℕ → ℤ) → (ℕ → ℤ) := fun ξ k ↦ x₀ + ∑ j ∈ range k, ξ j
  have hΦ : Measurable Φ := Measurable.of_eval fun _ ↦
    measurable_const.add (measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  let x := (u - x₀ - t * (p_pos - p_neg)) / (sd * Real.sqrt t)
  have hS1 : MeasurableSet {x : ℕ → ℤ | (x t : ℝ) ≤ u} :=
    show MeasurableSet ((fun x : ℕ → ℤ ↦ x t) ⁻¹' {z : ℤ | (z : ℝ) ≤ u}) from
      measurable_pi_apply t .of_discrete
  have hS2 : MeasurableSet {ω : ℕ → ℝ |
      (Real.sqrt Var[id; μr] * Real.sqrt t)⁻¹ * ∑ j ∈ range t, (ω j - ∫ s, s ∂μr) ≤ x} :=
    measurableSet_Iic.preimage (measurable_const.mul (measurable_sum _ fun j _ ↦
      (measurable_pi_apply j).sub measurable_const))
  have hpre : Φ ⁻¹' {x : ℕ → ℤ | (x t : ℝ) ≤ u} = castSeq ⁻¹' {ω : ℕ → ℝ |
      (Real.sqrt Var[id; μr] * Real.sqrt t)⁻¹ * ∑ j ∈ range t, (ω j - ∫ s, s ∂μr) ≤ x} := by
    ext ξ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Φ, castSeq, hsd_eq]; rw [hmean]
    have hsc : 0 < sd * Real.sqrt t := mul_pos hsd (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht1))
    rw [show ∑ j ∈ range t, ((ξ j : ℝ) - (p_pos - p_neg)) =
        ((x₀ + ∑ j ∈ range t, ξ j : ℤ) : ℝ) - x₀ - t * (p_pos - p_neg) from by
      simp [sum_sub_distrib]; ring, ← div_eq_inv_mul]
    exact ⟨fun h ↦ div_le_div_of_nonneg_right (by linarith) hsc.le,
      fun h ↦ by have := (div_le_div_iff_of_pos_right hsc).mp h; linarith⟩
  rw [← infinitePi_nnStep_map_walk p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀,
    map_measureReal_apply hΦ hS1, hpre, ← map_measureReal_apply hcast_m hS2,
    Measure.infinitePi_map_pi _ fun _ ↦ Measurable.of_discrete]; exact hBE t ht1 x

private lemma exists_zero_step1 {f : ℕ → ℤ} (hs : ∀ t, |f (t + 1) - f t| ≤ 1)
    {a b : ℕ} (hab : a ≤ b) (hsg : (0 ≤ f a ∧ f b ≤ 0) ∨ (f a ≤ 0 ∧ 0 ≤ f b)) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ f t = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; induction d generalizing a with
  | zero => simp only [Nat.add_zero] at hsg; exact ⟨a, le_rfl, le_rfl, by omega⟩
  | succ d ih =>
    rcases eq_or_ne (f a) 0 with h0 | _; · exact ⟨a, le_rfl, by omega, h0⟩
    · have hst := abs_le.mp (hs a)
      obtain ⟨t, ht1, ht2, hft⟩ := ih (a := a + 1) (by omega) (by rcases hsg with ⟨_, _⟩ | ⟨_, _⟩
        <;> [left; right] <;> exact ⟨by omega, by rwa [show a + 1 + d = a + (d + 1) by omega]⟩)
      exact ⟨t, by omega, by omega, hft⟩

private lemma iIndep_blocks {μs : Measure ℤ} [IsProbabilityMeasure μs] {T : ℕ → ℕ}
    (hT : StrictMono T) {S : ℕ → Set ℝ} (hS : ∀ k, MeasurableSet (S k)) :
    iIndepSet (fun k : ℕ ↦ {ξ : ℕ → ℤ | (∑ j ∈ Ico (T k) (T (k + 1)), (ξ j : ℝ)) ∈ S k})
      (Measure.infinitePi fun _ : ℕ ↦ μs) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ μs
  let blk : ℕ → Finset ℕ := fun k ↦ Ico (T k) (T (k + 1))
  let E : ℕ → Set (ℕ → ℤ) := fun k ↦ {ξ | (∑ j ∈ blk k, (ξ j : ℝ)) ∈ S k}
  have hI_disj : Pairwise fun j k ↦ Disjoint (blk j) (blk k) := fun j k hne ↦ by
    wlog hjk : j < k generalizing j k
    · exact (this k j hne.symm (lt_of_le_of_ne (not_lt.mp hjk) hne.symm)).symm
    refine disjoint_left.mpr fun m hmj hmk ↦ ?_; simp only [blk, mem_Ico] at hmj hmk
    have := hT.monotone (Nat.succ_le_of_lt hjk); rw [Nat.succ_eq_add_one] at this; omega
  have hE_m : ∀ k, MeasurableSet (E k) := fun k ↦ (hS k).preimage
    (measurable_sum _ fun j _ ↦ Measurable.of_discrete.comp (measurable_pi_apply j))
  have hφ_inj : Function.Injective (fun p : Σ k : ℕ, blk k ↦ p.2.1) :=
    fun ⟨k₁, i₁, hi₁⟩ ⟨k₂, i₂, hi₂⟩ heq ↦ by
      have hk : k₁ = k₂ := by_contra fun hne ↦
        disjoint_left.mp (hI_disj hne) hi₁ (by rw [show i₁ = i₂ from heq]; exact hi₂)
      subst hk; exact congrArg (Sigma.mk k₁) (Subtype.ext heq)
  let Ψ : (ℕ → ℤ) → (Π k : ℕ, blk k → ℤ) := fun ξ k i ↦ ξ i.1
  have hΨ_m : Measurable Ψ :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hΨ_map : P.map Ψ = Measure.infinitePi (fun k : ℕ ↦ Measure.infinitePi fun _ : blk k ↦ μs) :=
    by dsimp only [P]
       rw [show Ψ = ⇑(MeasurableEquiv.piCurry (fun _ _ ↦ ℤ)) ∘ (fun ξ p ↦ ξ p.2.1) from rfl,
         ← Measure.map_map (MeasurableEquiv.piCurry _).measurable
           (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply p.2.1),
         Measure.map_infinitePi_infinitePi_of_inj hφ_inj,
         Measure.infinitePi_map_piCurry (X := fun _ _ ↦ ℤ) (fun _ _ ↦ μs)]
  let gB : (k : ℕ) → (Π j : ℕ, blk j → ℤ) → ℝ := fun k y ↦ ∑ i, (y k i : ℝ)
  have hgB_m : ∀ k, Measurable (fun y : blk k → ℤ ↦ ∑ i, (y i : ℝ)) := fun _ ↦
    measurable_sum univ fun i _ ↦ Measurable.of_discrete.comp (measurable_pi_apply i)
  have hindB : iIndepFun gB (P.map Ψ) := by rw [hΨ_map]; exact iIndepFun_infinitePi hgB_m
  refine (iIndepSet_iff_meas_biInter hE_m).mpr fun s ↦ ?_
  have hpre : ∀ k, E k = Ψ ⁻¹' (gB k ⁻¹' S k) := fun k ↦ by
    ext ξ; simp [E, gB, Ψ, sum_attach (blk k) (fun i ↦ (ξ i : ℝ))]
  have hm_inter : MeasurableSet (⋂ k ∈ s, gB k ⁻¹' S k) := .iInter fun k ↦ .iInter fun _ ↦
    (hS k).preimage ((hgB_m k).comp (measurable_pi_apply k))
  rw [show ⋂ k ∈ s, E k = Ψ ⁻¹' (⋂ k ∈ s, gB k ⁻¹' S k) from by
      ext ξ; simp only [Set.mem_iInter, Set.mem_preimage]
      exact forall₂_congr fun k _ ↦ by simp only [hpre k, Set.mem_preimage],
    ← Measure.map_apply hΨ_m hm_inter,
    hindB.measure_inter_preimage_eq_mul s (sets := S) fun k _ ↦ hS k]
  exact prod_congr rfl fun k _ ↦ by
    rw [Measure.map_apply hΨ_m (show MeasurableSet (gB k ⁻¹' S k) from
      (hS k).preimage ((hgB_m k).comp (measurable_pi_apply k))), ← hpre k]

private lemma ae_freq_iIndep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} (hEm : ∀ k, MeasurableSet (E k))
    (hind : iIndepSet E P) {c : ℝ} (hc : 0 < c) (hge : ∀ k, ENNReal.ofReal c ≤ P (E k)) :
    ∀ᵐ ω ∂P, ∃ᶠ k in atTop, ω ∈ E k := by
  have htop : (∑' k, P (E k)) = ∞ := by_contra fun hne ↦ by
    have hfin : ∀ k, P (E k) ≠ ∞ := fun k ↦ ne_top_of_le_ne_top hne (le_tsum (fun k ↦ P (E k)) k)
    have hsum : Summable fun k ↦ (P (E k)).toReal := summable_of_sum_range_le
      (fun _ ↦ ENNReal.toReal_nonneg) fun N ↦ by
        rw [← ENNReal.toReal_sum fun k _ ↦ hfin k]; exact ENNReal.toReal_mono hne (sum_le_tsum _)
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hsum.tendsto_atTop_zero.eventually (Iio_mem_nhds hc))
    linarith [hk k le_rfl, show c ≤ (P (E k)).toReal by
      simpa [ENNReal.toReal_ofReal hc.le] using ENNReal.toReal_mono (hfin k) (hge k)]
  have hm_lim : MeasurableSet (limsup E atTop) := by
    rw [show limsup E atTop = ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : N ≤ k), E k by
      ext ω; simp [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]]
    exact .iInter fun _ ↦ .iUnion fun k ↦ .iUnion fun _ ↦ hEm k
  have hc0 : P (limsup E atTop)ᶜ = 0 := by
    rw [measure_compl hm_lim (measure_ne_top _ _), measure_univ,
      measure_limsup_eq_one hEm hind htop, tsub_self]
  filter_upwards [ae_iff.mpr hc0] with ω hω
  simpa [Filter.mem_limsup_iff_frequently_mem] using hω

/-- Recurrence to `0` for the unbiased nearest-neighbor random walk (`p_pos = p_neg`). -/
theorem nnWalkMeasure_ae_frequently_eq_zero_of_eq (p_neg p_zero p_pos : ℝ)
    (hneg : 0 < p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 < p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (heq : p_pos = p_neg) (x₀ : ℤ) :
    ∀ᵐ x ∂nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀,
      ∃ᶠ t : ℕ in atTop, x t = 0 := by
  let μs := (nnStepPMF p_neg p_zero p_pos hneg.le hzero hpos.le hsum).toMeasure
  let P := Measure.infinitePi fun _ : ℕ ↦ μs
  let Φ : (ℕ → ℤ) → (ℕ → ℤ) := fun ξ t ↦ x₀ + ∑ j ∈ range t, ξ j
  have hΦ : Measurable Φ := Measurable.of_eval fun _ ↦
    measurable_const.add (measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  rw [← infinitePi_nnStep_map_walk p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀,
    ae_map_iff hΦ.aemeasurable msFreqZero]
  let sig := Real.sqrt (4 * p_neg * p_pos + p_zero * (p_neg + p_pos))
  obtain ⟨hsig, K_BE, hK_BE, hBE⟩ := nnWalk_BE hneg hzero hpos hsum 0
  let c1 := 1 - cdf (gaussianReal 0 1) 1; let c2 := cdf (gaussianReal 0 1) (-1); let δ := min c1 c2
  have hδ : 0 < δ := lt_min
    (by linarith [gaussian_Ioc_pos (by norm_num : (1 : ℝ) < 2), cdf_le_one (gaussianReal 0 1) 2])
    (by linarith [gaussian_Ioc_pos (by norm_num : (-2 : ℝ) < -1),
      cdf_nonneg (gaussianReal 0 1) (-2)])
  let C₀ := max 1 (max (Nat.ceil (1 / sig ^ 2)) (Nat.ceil ((2 * K_BE / δ) ^ 2)))
  have hC₀_1 : 1 ≤ C₀ := le_max_left _ _
  have hC₀_sig : 1 ≤ sig * Real.sqrt C₀ := le_of_sq_le_sq (by
    rw [one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg C₀), mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos hsig)).mp ((Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_left _ _).trans (le_max_right 1 _)))) (by positivity)
  have hC₀_BE : K_BE / Real.sqrt C₀ ≤ δ / 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hC₀_1))]
    have hsq : (2 * K_BE / δ) ^ 2 ≤ (C₀ : ℝ) := (Nat.le_ceil ((2 * K_BE / δ) ^ 2)).trans
      (by exact_mod_cast (le_max_right _ _).trans (le_max_right 1 _))
    exact (by field_simp [hδ.ne']; rfl : K_BE ≤ (δ / 2) * (2 * K_BE / δ)).trans
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) (half_pos hδ).le)
  let T : ℕ → ℕ := Nat.rec 0 fun _ t ↦ t + C₀ * (x₀.natAbs + t + 1) ^ 2
  have hT_mono : StrictMono T := strictMono_nat_of_lt_succ fun k ↦ by
    have : 1 ≤ C₀ * (x₀.natAbs + T k + 1) ^ 2 := Nat.mul_pos hC₀_1 (sq_pos_of_pos (Nat.succ_pos _))
    change T k < T k + C₀ * (x₀.natAbs + T k + 1) ^ 2; omega
  let M : ℕ → ℕ := fun k ↦ x₀.natAbs + T k; let L : ℕ → ℕ := fun k ↦ C₀ * (M k + 1) ^ 2
  let S : ℕ → Set ℝ := fun k ↦
    if Even k then Set.Ici ((M k : ℝ) + 1) else Set.Iic (-((M k : ℝ) + 1))
  have hS_m : ∀ k, MeasurableSet (S k) := fun k ↦ by
    dsimp [S]; split_ifs <;> [exact measurableSet_Ici; exact measurableSet_Iic]
  let A : ℕ → Set (ℕ → ℤ) := fun k ↦ {ξ | (∑ j ∈ Ico (T k) (T (k + 1)), (ξ j : ℝ)) ∈ S k}
  have hA_m : ∀ k, MeasurableSet (A k) := fun k ↦ (hS_m k).preimage
    (measurable_sum _ fun j _ ↦ Measurable.of_discrete.comp (measurable_pi_apply j))
  have hA_ind : iIndepSet A P := iIndep_blocks hT_mono hS_m
  have hA_lb : ∀ k, ENNReal.ofReal (δ / 2) ≤ P (A k) := fun k ↦ by
    rw [← ofReal_measureReal]; refine ENNReal.ofReal_le_ofReal ?_
    let shZ : (ℕ → ℤ) → (ℕ → ℤ) := fun ξ j ↦ ξ (T k + j)
    let Φ₀ : (ℕ → ℤ) → (ℕ → ℤ) := fun ξ t ↦ ∑ j ∈ range t, ξ j
    have hΦ₀ : Measurable Φ₀ :=
      Measurable.of_eval fun _ ↦ measurable_sum _ fun j _ ↦ measurable_pi_apply j
    have hsh : Measurable shZ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hmap_k : P.map (Φ₀ ∘ shZ) =
        nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum 0 := by
      dsimp only [P, μs]; rw [← Measure.map_map hΦ₀ hsh,
        Measure.map_infinitePi_infinitePi_of_inj (add_right_injective (T k)),
        ← infinitePi_nnStep_map_walk p_neg p_zero p_pos hneg.le hzero hpos.le hsum 0]; simp [Φ₀]
    have hLk : 1 ≤ L k := Nat.mul_pos hC₀_1 (sq_pos_of_pos (Nat.succ_pos _))
    have hsum_Ico : ∀ ξ,
        ∑ j ∈ Ico (T k) (T (k + 1)), (ξ j : ℝ) = ((Φ₀ (shZ ξ) (L k) : ℤ) : ℝ) := fun ξ ↦ by
      have hd : T (k + 1) - T k = L k := by
        change T k + C₀ * (x₀.natAbs + T k + 1) ^ 2 - T k = _; dsimp [L, M]; omega
      dsimp only [Φ₀, shZ]; rw [Int.cast_sum, sum_Ico_eq_sum_range, hd]
    have hM_le_sig : (M k : ℝ) + 1 ≤ sig * Real.sqrt (L k : ℝ) := by
      rw [show (L k : ℝ) = (C₀ : ℝ) * ((M k : ℝ) + 1) ^ 2 by dsimp [L]; push_cast; ring,
        Real.sqrt_mul (Nat.cast_nonneg C₀), Real.sqrt_sq (by positivity), ← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hC₀_sig
    have hC₀_le_L : C₀ ≤ L k := Nat.le_mul_of_pos_right C₀ (sq_pos_of_pos (Nat.succ_pos _))
    have hBE_err : K_BE / Real.sqrt (L k : ℝ) ≤ δ / 2 := (div_le_div_of_nonneg_left hK_BE
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hC₀_1)) (Real.sqrt_le_sqrt (by exact_mod_cast hC₀_le_L))
      ).trans hC₀_BE
    have hd0 : p_pos - p_neg = 0 := sub_eq_zero.mpr heq
    have hden : (sig * Real.sqrt (L k : ℝ)) ≠ 0 :=
      (mul_pos hsig (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hLk))).ne'
    by_cases hk : Even k
    · let B : Set (ℕ → ℤ) := {x | (x (L k) : ℝ) ≤ sig * Real.sqrt (L k : ℝ)}
      have hB : MeasurableSet B := show MeasurableSet ((fun x : ℕ → ℤ ↦ x (L k)) ⁻¹'
          {z : ℤ | (z : ℝ) ≤ sig * Real.sqrt (L k : ℝ)}) from measurable_pi_apply (L k) .of_discrete
      have hbe := (abs_le.mp (hBE (L k) (sig * Real.sqrt (L k : ℝ)) hLk)).2
      rw [hd0, mul_zero, sub_zero, Int.cast_zero, sub_zero, div_self hden] at hbe
      refine le_trans ?_ (measureReal_mono (s₁ := (Φ₀ ∘ shZ) ⁻¹' Bᶜ) fun ξ hξ ↦ by
        simp only [A, S, hk, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_Ici, hsum_Ico]
        simp only [Set.mem_preimage, Set.mem_compl_iff, B, Set.mem_ofPred_eq, not_le] at hξ
        dsimp only [Function.comp_apply] at hξ; linarith)
      rw [← map_measureReal_apply (hΦ₀.comp hsh) hB.compl, hmap_k, measureReal_compl hB,
        probReal_univ]; linarith [min_le_left c1 c2]
    · let B : Set (ℕ → ℤ) := {x | (x (L k) : ℝ) ≤ -(sig * Real.sqrt (L k : ℝ))}
      have hB : MeasurableSet B := show MeasurableSet ((fun x : ℕ → ℤ ↦ x (L k)) ⁻¹'
          {z : ℤ | (z : ℝ) ≤ -(sig * Real.sqrt (L k : ℝ))}) from
        measurable_pi_apply (L k) .of_discrete
      have hbe := (abs_le.mp (hBE (L k) (-(sig * Real.sqrt (L k : ℝ))) hLk)).1
      rw [hd0, mul_zero, sub_zero, Int.cast_zero, sub_zero, neg_div, div_self hden] at hbe
      refine le_trans ?_ (measureReal_mono (s₁ := (Φ₀ ∘ shZ) ⁻¹' B) fun ξ hξ ↦ by
        simp only [A, S, hk, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_Iic, hsum_Ico]
        simp only [Set.mem_preimage, B, Set.mem_ofPred_eq] at hξ
        dsimp only [Function.comp_apply] at hξ; linarith)
      rw [← map_measureReal_apply (hΦ₀.comp hsh) hB, hmap_k]; linarith [min_le_right c1 c2]
  filter_upwards [ae_freq_iIndep (fun k ↦ hA_m (2 * k)) (hA_ind.precomp (g := fun k ↦ 2 * k)
      (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))) (half_pos hδ) fun k ↦ hA_lb (2 * k),
    ae_freq_iIndep (fun k ↦ hA_m (2 * k + 1)) (hA_ind.precomp (g := fun k ↦ 2 * k + 1)
      fun _ _ h ↦ by dsimp at h; omega) (half_pos hδ) fun k ↦ hA_lb (2 * k + 1),
    ae_all_iff.mpr fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μs) j
      ).quasiMeasurePreserving.ae (nnStep_ae_mem hneg.le hzero hpos.le hsum)] with ξ h_ev h_od h_st
  simp only [Function.eval, Set.mem_insert_iff, Set.mem_singleton_iff] at h_st
  have hstep1 : ∀ t, |Φ ξ (t + 1) - Φ ξ t| ≤ 1 := fun t ↦ by
    rw [show Φ ξ (t + 1) - Φ ξ t = ξ t from by dsimp [Φ]; rw [sum_range_succ]; ring]
    rcases h_st t with h | h | h <;> rw [h] <;> norm_num
  have hM_bd : ∀ k, |Φ ξ (T k)| ≤ (M k : ℤ) := fun k ↦ by
    have hsum_bd : |∑ j ∈ range (T k), ξ j| ≤ (T k : ℤ) := (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun j _ ↦ by
        rcases h_st j with h | h | h <;> rw [h] <;> norm_num).trans_eq (by simp))
    have htri := abs_add_le x₀ (∑ j ∈ range (T k), ξ j)
    have hx₀_abs : |x₀| = (x₀.natAbs : ℤ) := (Int.natCast_natAbs x₀).symm
    dsimp only [Φ, M]; push_cast; linarith
  have hT_ev : Tendsto (fun k : ℕ ↦ T (2 * k + 1)) atTop atTop := show Tendsto
    (T ∘ fun k : ℕ ↦ 2 * k + 1) atTop atTop from hT_mono.tendsto_atTop.comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩)
  rw [Filter.frequently_atTop]; intro N
  obtain ⟨k₁, hk₁_A, hk₁_T⟩ := (h_ev.and_eventually (hT_ev.eventually_ge_atTop N)).exists
  obtain ⟨k₂, hk₂_A, _⟩ := (h_od.and_eventually (eventually_ge_atTop k₁)).exists
  have hpos1 : 0 ≤ Φ ξ (T (2 * k₁ + 1)) := by
    have hr1 : (((M (2 * k₁) : ℤ) + 1 : ℤ) : ℝ) ≤
        ((∑ j ∈ Ico (T (2 * k₁)) (T (2 * k₁ + 1)), ξ j : ℤ) : ℝ) := by
      simp only [A, S, even_two_mul k₁, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_Ici] at hk₁_A
      push_cast; exact hk₁_A
    have hA1z : (M (2 * k₁) : ℤ) + 1 ≤ ∑ j ∈ Ico (T (2 * k₁)) (T (2 * k₁ + 1)), ξ j := by
      exact_mod_cast hr1
    have hsp : Φ ξ (T (2 * k₁ + 1)) = Φ ξ (T (2 * k₁)) +
        ∑ j ∈ Ico (T (2 * k₁)) (T (2 * k₁ + 1)), ξ j := by
      dsimp only [Φ]; rw [← sum_range_add_sum_Ico _ (hT_mono.monotone (Nat.le_succ _))]; ring
    linarith [(abs_le.mp (hM_bd (2 * k₁))).1]
  have hneg2 : Φ ξ (T (2 * k₂ + 2)) ≤ 0 := by
    have hr2 : ((∑ j ∈ Ico (T (2 * k₂ + 1)) (T (2 * k₂ + 2)), ξ j : ℤ) : ℝ) ≤
        ((-((M (2 * k₂ + 1) : ℤ) + 1) : ℤ) : ℝ) := by
      simp only [A, S, show ¬ Even (2 * k₂ + 1) by simp, ↓reduceIte,
        Set.mem_ofPred_eq, Set.mem_Iic] at hk₂_A; push_cast; exact hk₂_A
    have hA2z : ∑ j ∈ Ico (T (2 * k₂ + 1)) (T (2 * k₂ + 2)), ξ j ≤
        -((M (2 * k₂ + 1) : ℤ) + 1) := by exact_mod_cast hr2
    have hsp : Φ ξ (T (2 * k₂ + 2)) = Φ ξ (T (2 * k₂ + 1)) +
        ∑ j ∈ Ico (T (2 * k₂ + 1)) (T (2 * k₂ + 2)), ξ j := by
      dsimp only [Φ]
      rw [← sum_range_add_sum_Ico _ (hT_mono.monotone (Nat.le_succ (2 * k₂ + 1)))]; ring
    linarith [(abs_le.mp (hM_bd (2 * k₂ + 1))).2]
  obtain ⟨t, ht1, _, hft⟩ := exists_zero_step1 hstep1
    (hT_mono.monotone (by omega : 2 * k₁ + 1 ≤ 2 * k₂ + 2)) (Or.inl ⟨hpos1, hneg2⟩)
  exact ⟨t, hk₁_T.trans ht1, hft⟩

/-- In any coupling with an unbiased nearest-neighbor random walk (`p_pos = p_neg`), `X'_t = 0`
occurs infinitely often almost surely (`permuted-RW-20.tex`, Remark at lines 772–773). -/
theorem ae_frequently_eq_zero_of_eq (p_neg p_zero p_pos : ℝ)
    (hneg : 0 < p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 < p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (heq : p_pos = p_neg) (x₀ : ℤ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure (ℕ → ℤ)} {X X' : Ω → ℕ → ℤ}
    (hcp : IsProcessCoupling P μ
      (nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀) X X') :
    ∀ᵐ ω ∂P, ∃ᶠ t : ℕ in atTop, X' ω t = 0 := by
  obtain ⟨_, _, hX', _, hmapX'⟩ := (isProcessCoupling_iff P _ _ X X').mp hcp
  exact (ae_map_iff hX'.aemeasurable msFreqZero).mp (hmapX'.symm ▸
    nnWalkMeasure_ae_frequently_eq_zero_of_eq p_neg p_zero p_pos hneg hzero hpos hsum heq x₀)

end RemarksBiasedAndUnbiased

section NonImprovability

/-- In any coupling `(X_t, X'_t)` of two copies of a non-trivial nearest-neighbor random walk on
`ℤ` and any `c > 0`, the event `{X'_t - X_t < c √t i.o.}` has positive probability
(`permuted-RW-20.tex`, Remark at lines 776–778). -/
theorem pos_measure_frequently_sub_lt_sqrt (p_neg p_zero p_pos : ℝ)
    (hneg : 0 < p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 < p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (x₀ : ℤ) {c : ℝ} (hc : 0 < c)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X X' : Ω → ℕ → ℤ}
    (hcp : IsProcessCoupling P
      (nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀)
      (nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀) X X') :
    0 < P {ω | ∃ᶠ t : ℕ in atTop, ((X' ω t - X ω t : ℤ) : ℝ) < c * Real.sqrt (t : ℝ)} := by
  obtain ⟨hP, hX, hX', hmapX, hmapX'⟩ := (isProcessCoupling_iff P _ _ X X').mp hcp
  let μ := nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀
  let dr := p_pos - p_neg; let sig := Real.sqrt (4 * p_neg * p_pos + p_zero * (p_neg + p_pos))
  obtain ⟨hsig, K_BE, _, hBE⟩ := nnWalk_BE hneg hzero hpos hsum x₀
  let δ := cdf (gaussianReal 0 1) (c / (2 * sig)) - cdf (gaussianReal 0 1) 0
  have hδ : 0 < δ := gaussian_Ioc_pos (div_pos hc (by positivity))
  have htend : Tendsto (fun t : ℕ ↦ 2 * K_BE / Real.sqrt t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_mul (2 * K_BE)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (Iic_mem_nhds (half_pos hδ)))
  let B₀ : ℕ → Set (ℕ → ℤ) := fun t ↦ {x | (x t : ℝ) < (x₀ : ℝ) + t * dr}
  let B₁ : ℕ → Set (ℕ → ℤ) := fun t ↦ {x | (x t : ℝ) ≤ (x₀ : ℝ) + t * dr + (c / 2) * Real.sqrt t}
  have hB₀ : ∀ t, MeasurableSet (B₀ t) := fun t ↦ show MeasurableSet ((fun x : ℕ → ℤ ↦ x t) ⁻¹'
      {z : ℤ | (z : ℝ) < (x₀ : ℝ) + t * dr}) from measurable_pi_apply t .of_discrete
  have hB₁ : ∀ t, MeasurableSet (B₁ t) := fun t ↦ show MeasurableSet ((fun x : ℕ → ℤ ↦ x t) ⁻¹'
      {z : ℤ | (z : ℝ) ≤ (x₀ : ℝ) + t * dr + (c / 2) * Real.sqrt t}) from
    measurable_pi_apply t .of_discrete
  let A : ℕ → Set Ω := fun t ↦ (X ⁻¹' (B₀ t)ᶜ) ∩ (X' ⁻¹' B₁ t)
  have hA_lb : ∀ t : ℕ, max N₀ 1 ≤ t → δ / 2 ≤ P.real (A t) := fun t ht ↦ by
    have ht1 : 1 ≤ t := (le_max_right N₀ 1).trans ht
    have hsq : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht1)
    have hEc : P.real (X ⁻¹' (B₀ t)ᶜ) = 1 - μ.real (B₀ t) := by rw [← map_measureReal_apply hX
      (hB₀ t).compl, hmapX, measureReal_compl (hB₀ t), probReal_univ]
    have hFc : P.real (X' ⁻¹' (B₁ t)ᶜ) = 1 - μ.real (B₁ t) := by rw [← map_measureReal_apply hX'
      (hB₁ t).compl, hmapX', measureReal_compl (hB₁ t), probReal_univ]
    have hE_le : μ.real (B₀ t) ≤ cdf (gaussianReal 0 1) 0 + K_BE / Real.sqrt t := by
      have hbe := (abs_le.mp (hBE t ((x₀ : ℝ) + t * dr) ht1)).2
      rw [show ((x₀ : ℝ) + t * dr - x₀ - t * (p_pos - p_neg)) / (sig * Real.sqrt t) = 0 from by
        dsimp [dr]; ring] at hbe
      linarith [measureReal_mono (μ := μ) (s₁ := B₀ t)
        (s₂ := {x : ℕ → ℤ | (x t : ℝ) ≤ (x₀ : ℝ) + t * dr}) fun _ (h : _ < _) ↦ h.le]
    have hFc_ge : cdf (gaussianReal 0 1) (c / (2 * sig)) - K_BE / Real.sqrt t ≤ μ.real (B₁ t) := by
      have hbe := (abs_le.mp (hBE t ((x₀ : ℝ) + t * dr + (c / 2) * Real.sqrt t) ht1)).1
      rw [show ((x₀ : ℝ) + t * dr + (c / 2) * Real.sqrt t - x₀ - t * (p_pos - p_neg)) /
          (sig * Real.sqrt t) = c / (2 * sig) from by
        dsimp [dr]; field_simp [hsq.ne', hsig.ne']; ring] at hbe; linarith
    have hdiff : P.real (X ⁻¹' (B₀ t)ᶜ) - P.real (X' ⁻¹' (B₁ t)ᶜ) ≤ P.real (A t) := by
      linarith [(measureReal_mono (μ := P) (show X ⁻¹' (B₀ t)ᶜ ⊆ A t ∪ (X' ⁻¹' (B₁ t)ᶜ) from
        fun ω h ↦ by by_cases h1 : ω ∈ X' ⁻¹' B₁ t <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr h1])
        ).trans (measureReal_union_le _ _)]
    have herr := hN₀ t ((le_max_left N₀ 1).trans ht); rw [mul_div_assoc] at herr
    dsimp only [δ] at herr ⊢; linarith
  let S : ℕ → Set Ω := fun N ↦
    ⋂ t : ℕ, ⋂ (_ : N ≤ t), {ω | c * Real.sqrt (t : ℝ) ≤ ((X' ω t - X ω t : ℤ) : ℝ)}
  have hS_m : ∀ N, MeasurableSet (S N) := fun _ ↦ .iInter fun t ↦ .iInter fun _ ↦
    measurableSet_Ici.preimage ((Measurable.of_discrete (f := fun z : ℤ ↦ (z : ℝ))).comp
      (((measurable_pi_apply t).comp hX').sub ((measurable_pi_apply t).comp hX)))
  have hS_le : ∀ N : ℕ, P (S N) ≤ ENNReal.ofReal (1 - δ / 2) := fun N ↦ by
    let t := max N (max N₀ 1)
    have ht1 : 1 ≤ t := (le_max_right N₀ 1).trans (le_max_right N _)
    have hsub : S N ⊆ (A t)ᶜ := fun ω hω ⟨h1, h2⟩ ↦ by
      simp only [S, Set.mem_iInter, Set.mem_ofPred_eq] at hω
      simp only [Set.mem_preimage, Set.mem_compl_iff, B₀, B₁, Set.mem_ofPred_eq, not_lt] at h1 h2
      have : ((X' ω t - X ω t : ℤ) : ℝ) < c * Real.sqrt (t : ℝ) := by
        push_cast
        linarith [mul_pos (half_pos hc) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht1))]
      linarith [hω t (le_max_left _ _)]
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal (s := (A t)ᶜ),
      measureReal_compl ((hX (hB₀ t).compl).inter (hX' (hB₁ t))), probReal_univ]
    exact ENNReal.ofReal_le_ofReal (by linarith [hA_lb t (le_max_right _ _)])
  have hU_lt : P (⋃ N, S N) < 1 := by
    rw [(show Monotone S from fun _ _ hmn ω hω ↦ by
      simp only [S, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
      exact fun t ht ↦ hω t (hmn.trans ht)).measure_iUnion]
    refine lt_of_le_of_lt (iSup_le hS_le) ?_
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  rw [← show (⋃ N, S N)ᶜ = {ω | ∃ᶠ t : ℕ in atTop, ((X' ω t - X ω t : ℤ) : ℝ) <
      c * Real.sqrt (t : ℝ)} from by ext ω; simp [S, Filter.frequently_atTop, not_le],
    measure_compl (.iUnion hS_m) (measure_ne_top _ _), measure_univ]
  exact tsub_pos_iff_lt.mpr hU_lt

/-- No coupling of two copies of a non-trivial nearest-neighbor random walk on `ℤ` can achieve
`X'_t - X_t ≥ c √t` eventually almost surely (`permuted-RW-20.tex`, Remark at lines 776–778). -/
theorem not_improvable_to_sqrt (p_neg p_zero p_pos : ℝ)
    (hneg : 0 < p_neg) (hzero : 0 ≤ p_zero) (hpos : 0 < p_pos)
    (hsum : p_neg + p_zero + p_pos = 1) (x₀ : ℤ) {c : ℝ} (hc : 0 < c)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X X' : Ω → ℕ → ℤ}
    (hcp : IsProcessCoupling P
      (nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀)
      (nnWalkMeasure p_neg p_zero p_pos hneg.le hzero hpos.le hsum x₀) X X') :
    ¬ ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop, c * Real.sqrt (t : ℝ) ≤ ((X' ω t - X ω t : ℤ) : ℝ) := by
  intro hae
  exact (pos_measure_frequently_sub_lt_sqrt p_neg p_zero p_pos hneg hzero hpos hsum x₀ hc hcp).ne'
    (by rw [show {ω | ∃ᶠ t : ℕ in atTop, ((X' ω t - X ω t : ℤ) : ℝ) < c * Real.sqrt (t : ℝ)} =
        {ω | ¬ ∀ᶠ t : ℕ in atTop, c * Real.sqrt (t : ℝ) ≤ ((X' ω t - X ω t : ℤ) : ℝ)} from by
      ext ω; simp [Filter.frequently_atTop]]; exact ae_iff.mp hae)

end NonImprovability

end Papers.arxiv_2302_00760
