module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import Papers.arxiv_2303_15992.Representation

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import Papers.arxiv_2303_15992.DiscontinuousBlock
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Benchmark Moment Computations and Source-Errata Counterexamples for Lemma 3.1

This module establishes the benchmark jump-moment evaluations and compiled-source discrepancies
counterexamples accompanying Lemma 3.1 (`\label{LemRepresentationf}`, Decomposition Lemma) of
Frühwirth and Hauke (`arXiv:2303.15992`):

- **Failure of the literal prefix-sum model** (`not_periodicBirkhoffSum_sub_literalModel_bdd`):
  with the printed prefix sums `c_i = ∑_{j ≤ i} A_j` (`literalRatDiscModelFun`), for the genuine
  Definition 1.1 observable `f(t) = 1_{[1/4, 1/2)}({t})` (`x = ![1/4, 1/2]`, `A = ![-1, 1]`),
  `S_N(f, α, 0) - S_N(g, α, 0) = S_N(1_{[0, 1/2)}({·}), α, 0)` is unbounded in `N` for
  Lebesgue-almost every `α ∈ [0, 1)`.
- **Jump moments of Ralston's `1/2`-discrepancy observable** (`ralston_half_discrepancy_moments`):
  for `f(t) = 1_{[0, 1/2)}({t}) - 1_{[1/2, 1)}({t})` (`x = ![0, 1/2]`, Corollary 2,
  `\label{special_fct_dens_1}`), both `totalBreakJump f x = 0` and the literal `meanJumpMoment f x =
  0` vanish, whereas the repaired `tailJumpMoment f x = 1 ≠ 0`.
- **Non-invariance of `\eqref{aici_condition}` and of `tailJumpMoment ≠ 0` under rational shifts**
  (`not_translationInvariant_aiciCondition`, `not_translationInvariant_tailMomentCondition`):
  rational translations `t ↦ f (t + y)` (`y ∈ [0, 1)`) do not preserve
  `totalBreakJump ≠ 0 ∨ meanJumpMoment ≠ 0` (already on `ν = 2`) nor
  `totalBreakJump ≠ 0 ∨ tailJumpMoment ≠ 0` (on `ν = 3` for the observable of the Remark after
  Proposition 3.4).

## Source correspondence

- `main.tex` (`arXiv:2303.15992`, Section 3, lines 393–425):
  - `\label{LemRepresentationf}` (Lemma 3.1): `not_periodicBirkhoffSum_sub_literalModel_bdd`,
    `ralston_half_discrepancy_moments`, `not_translationInvariant_aiciCondition`,
    `not_translationInvariant_tailMomentCondition`.
-/

@[expose] public section

open Dynamics Finset Filter Function MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2303_15992

section ErrataCounterexamples

private lemma boundedVariationOn_zero_fun (S : Set ℝ) :
    BoundedVariationOn (fun _ : ℝ ↦ (0 : ℝ)) S := by
  have h0 : eVariationOn (fun _ : ℝ ↦ (0 : ℝ)) S = 0 :=
    (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ by simp
  rw [BoundedVariationOn, h0]; exact ENNReal.zero_ne_top

private lemma integrableOn_indicator_Ico_fract (a b : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract t))
      (Set.Ico (0 : ℝ) 1) := by
  have heq : Set.EqOn (fun t : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract t))
      ((Set.Ico a b).indicator (1 : ℝ → ℝ)) (Set.Ico (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only; rw [Int.fract_eq_self.mpr ht]
  exact ((integrableOn_const (hs := by simp)).indicator measurableSet_Ico).congr_fun
    heq.symm measurableSet_Ico

private lemma indicator_Ico_hasDerivAt_of_ne {a b t : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1)
    (htIco : t ∈ Set.Ico (0 : ℝ) 1) (hta : t ≠ a) (htb : t ≠ b) :
    HasDerivAt (fun u : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract u)) 0 t := by
  by_cases h0 : t = 0
  · subst h0
    have hδ_pos : 0 < min a (1 - b) := lt_min (lt_of_le_of_ne ha0 hta) (sub_pos.mpr hb1)
    have hev : (fun u : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract u)) =ᶠ[𝓝 (0 : ℝ)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos] with u hu
      by_cases hu0 : 0 ≤ u
      · rw [Int.fract_eq_self.mpr ⟨hu0, hu.2.trans ((min_le_left _ _).trans_lt (hab.trans hb1))⟩,
          Set.indicator_of_notMem fun (hm : u ∈ Set.Ico a b) ↦ by
            linarith [hm.1, hu.2, min_le_left a (1 - b)]]
      · have hfr : Int.fract u = u + 1 := by
          rw [← Int.fract_add_one]
          exact Int.fract_eq_self.mpr ⟨by linarith [hu.1, min_le_right a (1 - b)], by linarith⟩
        rw [hfr, Set.indicator_of_notMem fun (hm : u + 1 ∈ Set.Ico a b) ↦ by
          linarith [hm.2, hu.1, min_le_right a (1 - b)]]
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  · have ht_pos : 0 < t := lt_of_le_of_ne htIco.1 (Ne.symm h0)
    by_cases hmem : t ∈ Set.Ico a b
    · have hev : (fun u : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract u)) =ᶠ[𝓝 t]
          fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hmem.1 hta.symm) hmem.2] with u hu
        rw [Int.fract_eq_self.mpr ⟨ha0.trans hu.1.le, hu.2.trans hb1⟩,
          Set.indicator_of_mem (⟨hu.1.le, hu.2⟩ : u ∈ Set.Ico a b), Pi.one_apply]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
    · rcases lt_or_gt_of_ne hta with hlt_a | hgt_a
      · have hev : (fun u : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract u)) =ᶠ[𝓝 t]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioo_mem_nhds ht_pos hlt_a] with u hu
          rw [Int.fract_eq_self.mpr ⟨hu.1.le, hu.2.trans (hab.trans hb1)⟩,
            Set.indicator_of_notMem fun (hm : u ∈ Set.Ico a b) ↦ not_lt.mpr hm.1 hu.2]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      · have hgt_b : b < t := (lt_or_gt_of_ne htb).resolve_left fun h ↦ hmem ⟨hgt_a.le, h⟩
        have hev : (fun u : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract u)) =ᶠ[𝓝 t]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioo_mem_nhds hgt_b htIco.2] with u hu
          rw [Int.fract_eq_self.mpr ⟨(ha0.trans hab.le).trans hu.1.le, hu.2⟩,
            Set.indicator_of_notMem fun (hm : u ∈ Set.Ico a b) ↦ not_lt.mpr hu.1.le hm.2]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma indicator_Ico_tendsto_left_left {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    Tendsto (fun u : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract u)) (𝓝[<] a) (𝓝 0) := by
  have hev : (fun u : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract u)) =ᶠ[𝓝[<] a]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT ha0] with u hu
    rw [Int.fract_eq_self.mpr ⟨hu.1.le, hu.2.trans (hab.trans hb1)⟩,
      Set.indicator_of_notMem fun (hm : u ∈ Set.Ico a b) ↦ not_lt.mpr hm.1 hu.2]
  exact tendsto_const_nhds.congr' hev.symm

private lemma indicator_Ico_tendsto_right_left {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hb1 : b < 1) :
    Tendsto (fun u : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract u)) (𝓝[>] a) (𝓝 1) := by
  have hev : (fun u : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract u)) =ᶠ[𝓝[>] a]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT hab] with u hu
    rw [Int.fract_eq_self.mpr ⟨ha0.trans hu.1.le, hu.2.trans hb1⟩,
      Set.indicator_of_mem (⟨hu.1.le, hu.2⟩ : u ∈ Set.Ico a b), Pi.one_apply]
  exact tendsto_const_nhds.congr' hev.symm

private lemma indicator_Ico_tendsto_left_right {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hb1 : b < 1) :
    Tendsto (fun u : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract u)) (𝓝[<] b) (𝓝 1) := by
  have hev : (fun u : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract u)) =ᶠ[𝓝[<] b]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT hab] with u hu
    rw [Int.fract_eq_self.mpr ⟨ha0.trans hu.1.le, hu.2.trans hb1⟩,
      Set.indicator_of_mem (⟨hu.1.le, hu.2⟩ : u ∈ Set.Ico a b), Pi.one_apply]
  exact tendsto_const_nhds.congr' hev.symm

private lemma indicator_Ico_tendsto_right_right {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hb1 : b < 1) :
    Tendsto (fun u : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract u)) (𝓝[>] b) (𝓝 0) := by
  have hev : (fun u : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract u)) =ᶠ[𝓝[>] b]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT hb1] with u hu
    rw [Int.fract_eq_self.mpr ⟨(ha0.trans hab.le).trans hu.1.le, hu.2⟩,
      Set.indicator_of_notMem fun (hm : u ∈ Set.Ico a b) ↦ not_lt.mpr hu.1.le hm.2]
  exact tendsto_const_nhds.congr' hev.symm

private lemma indicator_Ico_zero_tendsto_left {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    Tendsto (fun u : ℝ ↦ (Set.Ico 0 b).indicator (1 : ℝ → ℝ) (Int.fract u)) (𝓝[<] (0 : ℝ))
      (𝓝 0) := by
  have hev : (fun u : ℝ ↦ (Set.Ico 0 b).indicator (1 : ℝ → ℝ) (Int.fract u)) =ᶠ[𝓝[<] (0 : ℝ)]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith : b - 1 < 0)] with u hu
    have hfr : Int.fract u = u + 1 := by
      rw [← Int.fract_add_one]
      exact Int.fract_eq_self.mpr ⟨by linarith [hu.1, hb0], by linarith [hu.2]⟩
    rw [hfr, Set.indicator_of_notMem fun (hm : u + 1 ∈ Set.Ico 0 b) ↦ by linarith [hm.2, hu.1]]
  exact tendsto_const_nhds.congr' hev.symm

private lemma indicator_Ico_zero_hasDerivAt_of_ne {b t : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (htIco : t ∈ Set.Ico (0 : ℝ) 1) (ht0 : t ≠ 0) (htb : t ≠ b) :
    HasDerivAt (fun u : ℝ ↦ (Set.Ico 0 b).indicator (1 : ℝ → ℝ) (Int.fract u)) 0 t := by
  have ht_pos : 0 < t := lt_of_le_of_ne htIco.1 (Ne.symm ht0)
  rcases lt_or_gt_of_ne htb with hlt | hgt
  · have hev : (fun u : ℝ ↦ (Set.Ico 0 b).indicator (1 : ℝ → ℝ) (Int.fract u)) =ᶠ[𝓝 t]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds ht_pos hlt] with u hu
      rw [Int.fract_eq_self.mpr ⟨hu.1.le, hu.2.trans hb1⟩,
        Set.indicator_of_mem (⟨hu.1.le, hu.2⟩ : u ∈ Set.Ico 0 b), Pi.one_apply]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  · have hev : (fun u : ℝ ↦ (Set.Ico 0 b).indicator (1 : ℝ → ℝ) (Int.fract u)) =ᶠ[𝓝 t]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hgt htIco.2] with u hu
      rw [Int.fract_eq_self.mpr ⟨hb0.le.trans hu.1.le, hu.2⟩,
        Set.indicator_of_notMem fun (hm : u ∈ Set.Ico 0 b) ↦ not_lt.mpr hu.1.le hm.2]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma measure_inter_unitIrr_eq {S : Set ℝ} (hsub : S ⊆ Set.Icc (0 : ℝ) 1) :
    volume (S ∩ {x ∈ Set.Ico (0 : ℝ) 1 | Irrational x}) = volume S := by
  have hrat : volume (Set.range (Rat.cast : ℚ → ℝ)) = 0 :=
    (Set.countable_range _).measure_zero volume
  have hdiff : S \ (S ∩ {x ∈ Set.Ico (0 : ℝ) 1 | Irrational x}) ⊆
      Set.range (Rat.cast : ℚ → ℝ) ∪ {1} := by
    intro x ⟨hxS, hnot⟩
    by_cases hx1 : x = 1
    · exact Or.inr hx1
    · left; by_contra hnotq
      exact hnot ⟨hxS, ⟨(hsub hxS).1, lt_of_le_of_ne (hsub hxS).2 hx1⟩, fun hq ↦ hnotq hq⟩
  have hnull : volume (S \ (S ∩ {x ∈ Set.Ico (0 : ℝ) 1 | Irrational x})) = 0 :=
    measure_mono_null hdiff (measure_union_null hrat (measure_singleton 1))
  exact le_antisymm (measure_mono Set.inter_subset_left) <| by
    have hcov : S ⊆ (S ∩ {x ∈ Set.Ico (0 : ℝ) 1 | Irrational x}) ∪
        (S \ (S ∩ {x ∈ Set.Ico (0 : ℝ) 1 | Irrational x})) := fun x hx ↦
      (em _).elim Or.inl fun hn ↦ Or.inr ⟨hx, hn⟩
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))

private lemma ae_restrict_Ico_exists_large_cfPartQuot_odd_convDen (M : ℕ) (hM : 1 ≤ M) :
    ∀ᵐ α ∂volume.restrict (Set.Ico (0 : ℝ) 1),
      Irrational α ∧ ∃ k : ℕ, 1 ≤ k ∧ M ≤ cfPartQuotNat α k ∧ ¬ (2 ∣ convDen α (k - 1)) := by
  let PosDigit := {a : ℕ // 1 ≤ a}
  let wordSeq : ∀ {d : ℕ}, (Fin d → PosDigit) → ℕ → ℕ :=
    fun {d} w j ↦ if _h : 1 ≤ j ∧ j ≤ d then (w ⟨j - 1, by omega⟩).1 else 1
  have hone_le : ∀ {d : ℕ} (w : Fin d → PosDigit) (j : ℕ), 1 ≤ wordSeq w j := fun w j ↦ by
    dsimp only [wordSeq]; split_ifs with h
    · exact (w ⟨j - 1, by omega⟩).2
    · exact le_rfl
  let unitIrr : Set ℝ := {x ∈ Set.Ico (0 : ℝ) 1 | Irrational x}
  let cylIrr : ∀ {d : ℕ}, (Fin d → PosDigit) → Set ℝ :=
    fun {d} w ↦ GenContFract.cylinder (wordSeq w) d ∩ unitIrr
  have hrat_null : volume (Set.range (Rat.cast : ℚ → ℝ)) = 0 :=
    (Set.countable_range _).measure_zero volume
  have hunitIrr_meas : MeasurableSet unitIrr := by
    rw [show unitIrr = Set.Ico (0 : ℝ) 1 \ Set.range (Rat.cast : ℚ → ℝ) by
      ext x; simp [unitIrr, Irrational]]
    exact measurableSet_Ico.diff (Set.countable_range _).measurableSet
  have hcyl_meas : ∀ {d : ℕ} (w : Fin d → PosDigit), MeasurableSet (cylIrr w) := fun w ↦
    (GenContFract.measurableSet_cylinder _ _).inter hunitIrr_meas
  have hcyl_disj : ∀ (d : ℕ), Pairwise fun w₁ w₂ : Fin d → PosDigit ↦
      Disjoint (cylIrr w₁) (cylIrr w₂) := fun d w₁ w₂ hne ↦ by
    have hex : ∃ i : Fin d, w₁ i ≠ w₂ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hneq : wordSeq w₁ (i.1 + 1) ≠ wordSeq w₂ (i.1 + 1) := by
      dsimp only [wordSeq]
      rw [dite_eq_left ⟨by omega, by omega⟩, dite_eq_left ⟨by omega, by omega⟩]
      exact fun h ↦ hi (Subtype.ext h)
    exact (GenContFract.disjoint_cylinder_of_exists_ne
      (fun j _ _ ↦ hone_le w₁ j) (fun j _ _ ↦ hone_le w₂ j)
      ⟨i.1 + 1, by omega, by omega, hneq⟩).mono Set.inter_subset_left Set.inter_subset_left
  have hcyl_iUnion : ∀ d : ℕ, (⋃ w : Fin d → PosDigit, cylIrr w) = unitIrr := fun d ↦ by
    ext x; simp only [Set.mem_iUnion, cylIrr, Set.mem_inter_iff]
    refine ⟨fun ⟨_, _, hx⟩ ↦ hx, fun ⟨hxIco, hirr⟩ ↦ ?_⟩
    have hpos : ∀ i : Fin d, 1 ≤ GenContFract.cfDigit x (i.1 + 1) := fun i ↦ by
      rw [GenContFract.cfDigit_eq_cfPartQuotNat hxIco]; exact one_le_cfPartQuotNat_succ hirr i.1
    let w : Fin d → PosDigit := fun i ↦ ⟨GenContFract.cfDigit x (i.1 + 1), hpos i⟩
    refine ⟨w, (GenContFract.mem_cylinder_iff_of_irrational hxIco hirr
      (fun j _ _ ↦ hone_le w j)).mpr fun j hj1 hjd ↦ ?_, hxIco, hirr⟩
    dsimp only [wordSeq, w]; rw [dite_eq_left ⟨hj1, hjd⟩, show j - 1 + 1 = j by omega]
  have hcyl_vol_eq : ∀ {d : ℕ} (w : Fin d → PosDigit),
      volume (cylIrr w) = volume (GenContFract.cylinder (wordSeq w) d) := fun w ↦
    measure_inter_unitIrr_eq fun _ hxc ↦
      GenContFract.closedCylinder_subset_Icc_zero_one (fun j _ _ ↦ hone_le w j)
        (GenContFract.cylinder_subset_closedCylinder _ _ hxc)
  have htail_bound : ∀ {d : ℕ} (w : Fin d → PosDigit),
      volume {x ∈ cylIrr w | GenContFract.cfDigit x (d + 1) < M} ≤
        ENNReal.ofReal (1 - 1 / (M : ℝ)) * volume (cylIrr w) := fun {d} w ↦ by
    have htail_eq : {x ∈ cylIrr w | M ≤ GenContFract.cfDigit x (d + 1)} =
        GenContFract.cylinderTailUnion (wordSeq w) d M ∩ unitIrr := by
      ext x; rw [GenContFract.cylinderTailUnion_def]
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, cylIrr, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨hxc, hxIco, hirr⟩, hge⟩
        have hdig := (GenContFract.mem_cylinder_iff_of_irrational hxIco hirr
          (fun j _ _ ↦ hone_le w j)).mp hxc
        refine ⟨⟨GenContFract.cfDigit x (d + 1), hge,
          (GenContFract.mem_cylinder_iff_of_irrational hxIco hirr ?_).mpr fun j hj1 hjd ↦ ?_⟩,
          hxIco, hirr⟩
        · intro j _ _; by_cases hje : j = d + 1
          · rw [hje, Function.update_self]; exact hM.trans hge
          · rw [Function.update_of_ne hje]; exact hone_le w j
        · by_cases hje : j = d + 1
          · rw [hje, Function.update_self]
          · rw [Function.update_of_ne hje]; exact hdig j hj1 (by omega)
      · rintro ⟨⟨m, hmM, hxm⟩, hxIco, hirr⟩
        have hpos_upd : ∀ j, 1 ≤ j → j ≤ d + 1 → 1 ≤ Function.update (wordSeq w) (d + 1) m j :=
          fun j _ _ ↦ by
            by_cases hje : j = d + 1
            · rw [hje, Function.update_self]; exact hM.trans hmM
            · rw [Function.update_of_ne hje]; exact hone_le w j
        have hdig := (GenContFract.mem_cylinder_iff_of_irrational hxIco hirr hpos_upd).mp hxm
        refine ⟨⟨(GenContFract.mem_cylinder_iff_of_irrational hxIco hirr
            (fun j _ _ ↦ hone_le w j)).mpr fun j hj1 hjd ↦ ?_, hxIco, hirr⟩, ?_⟩
        · have heq := hdig j hj1 (by omega); rwa [Function.update_of_ne (by omega)] at heq
        · have heq := hdig (d + 1) (by omega) le_rfl; rw [Function.update_self] at heq; omega
    have htail_vol : volume (GenContFract.cylinderTailUnion (wordSeq w) d M ∩ unitIrr) =
        volume (GenContFract.cylinderTailUnion (wordSeq w) d M) := by
      refine measure_inter_unitIrr_eq fun x hxt ↦ ?_
      rw [GenContFract.cylinderTailUnion_def] at hxt
      obtain ⟨m, hmM, hxm⟩ := Set.mem_iUnion₂.mp hxt
      refine GenContFract.closedCylinder_subset_Icc_zero_one (fun j _ _ ↦ ?_)
        (GenContFract.cylinder_subset_closedCylinder _ _ hxm)
      by_cases hje : j = d + 1
      · rw [hje, Function.update_self]; exact hM.trans hmM
      · rw [Function.update_of_ne hje]; exact hone_le w j
    have ha : ∀ j, 1 ≤ j → j ≤ d → 1 ≤ wordSeq w j := fun j _ _ ↦ hone_le w j
    have htail_ge : ENNReal.ofReal (1 / (M : ℝ)) * volume (cylIrr w) ≤
        volume {x ∈ cylIrr w | M ≤ GenContFract.cfDigit x (d + 1)} := by
      rw [htail_eq, htail_vol, hcyl_vol_eq]
      have htr := GenContFract.toReal_volume_cylinderTailUnion_eq_mul ha hM
      have hbd := (GenContFract.tail_ratio_bounds ha hM).1
      have hcyl_fin : volume (GenContFract.cylinder (wordSeq w) d) ≠ ⊤ := by
        rw [GenContFract.volume_cylinder ha]; exact ENNReal.ofReal_ne_top
      have htail_fin : volume (GenContFract.cylinderTailUnion (wordSeq w) d M) ≠ ⊤ := by
        rw [GenContFract.volume_cylinderTailUnion ha hM]
        exact ENNReal.ofReal_ne_top
      rw [← ENNReal.ofReal_toReal hcyl_fin, ← ENNReal.ofReal_toReal htail_fin,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (htr ▸ mul_le_mul_of_nonneg_right hbd ENNReal.toReal_nonneg)
    have hdisj : Disjoint {x ∈ cylIrr w | GenContFract.cfDigit x (d + 1) < M}
        {x ∈ cylIrr w | M ≤ GenContFract.cfDigit x (d + 1)} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.2 h1.2
    have hunion : {x ∈ cylIrr w | GenContFract.cfDigit x (d + 1) < M} ∪
        {x ∈ cylIrr w | M ≤ GenContFract.cfDigit x (d + 1)} = cylIrr w := by
      ext x; simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ (lt_or_ge _ _).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
    have hmeas_ge : MeasurableSet {x ∈ cylIrr w | M ≤ GenContFract.cfDigit x (d + 1)} :=
      (hcyl_meas w).inter (measurableSet_Ici.preimage (GenContFract.measurable_cfDigit (d + 1)))
    have hadd : volume {x ∈ cylIrr w | GenContFract.cfDigit x (d + 1) < M} +
        volume {x ∈ cylIrr w | M ≤ GenContFract.cfDigit x (d + 1)} = volume (cylIrr w) := by
      rw [← measure_union hdisj hmeas_ge, hunion]
    have hcyl_fin : volume (cylIrr w) ≠ ⊤ := by
      rw [hcyl_vol_eq, GenContFract.volume_cylinder ha]; exact ENNReal.ofReal_ne_top
    have h1M : 0 ≤ 1 - 1 / (M : ℝ) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith [(div_le_one (by positivity : (0 : ℝ) < (M : ℝ))).mpr hM1]
    have hsplit : ENNReal.ofReal (1 - 1 / (M : ℝ)) * volume (cylIrr w) +
        ENNReal.ofReal (1 / (M : ℝ)) * volume (cylIrr w) = volume (cylIrr w) := by
      rw [← add_mul, ← ENNReal.ofReal_add h1M (by positivity), sub_add_cancel, ENNReal.ofReal_one,
        one_mul]
    have hle_sum : volume {x ∈ cylIrr w | GenContFract.cfDigit x (d + 1) < M} +
        ENNReal.ofReal (1 / (M : ℝ)) * volume (cylIrr w) ≤
        ENNReal.ofReal (1 - 1 / (M : ℝ)) * volume (cylIrr w) +
        ENNReal.ofReal (1 / (M : ℝ)) * volume (cylIrr w) :=
      calc volume {x ∈ cylIrr w | GenContFract.cfDigit x (d + 1) < M} +
            ENNReal.ofReal (1 / (M : ℝ)) * volume (cylIrr w)
          ≤ volume {x ∈ cylIrr w | GenContFract.cfDigit x (d + 1) < M} +
              volume {x ∈ cylIrr w | M ≤ GenContFract.cfDigit x (d + 1)} :=
            add_le_add_right htail_ge _
        _ = volume (cylIrr w) := hadd
        _ = ENNReal.ofReal (1 - 1 / (M : ℝ)) * volume (cylIrr w) +
              ENNReal.ofReal (1 / (M : ℝ)) * volume (cylIrr w) := hsplit.symm
    exact (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcyl_fin)).mp hle_sum
  let Bad : ℕ → Set ℝ := fun K ↦
    {x ∈ unitIrr | ∀ k, 1 ≤ k → k ≤ K → ¬ (2 ∣ convDen x (k - 1)) → cfPartQuotNat x k < M}
  have hBad_step : ∀ K : ℕ,
      volume (Bad (K + 2)) ≤ ENNReal.ofReal (1 - 1 / (M : ℝ)) * volume (Bad K) := fun K ↦ by
    let Idx := {w : Fin K → PosDigit //
      ∀ k, 1 ≤ k → k ≤ K → ¬ (2 ∣ GenContFract.cfDenSeq (wordSeq w) (k - 1)) → wordSeq w k < M}
    have hBad_eq : Bad K = ⋃ w : Idx, cylIrr w.1 := by
      ext x; simp only [Bad, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, Idx]
      constructor
      · rintro ⟨⟨hxIco, hirr⟩, hbd⟩
        have hmem : x ∈ ⋃ w : Fin K → PosDigit, cylIrr w := by
          rw [hcyl_iUnion]; exact ⟨hxIco, hirr⟩
        obtain ⟨w, hxc, _, _⟩ := Set.mem_iUnion.mp hmem
        have hdig := (GenContFract.mem_cylinder_iff_of_irrational hxIco hirr
          (fun j _ _ ↦ hone_le w j)).mp hxc
        refine ⟨w, fun k hk1 hkn hodd ↦ ?_, hxc, hxIco, hirr⟩
        have hden_eq : GenContFract.cfDenSeq (wordSeq w) (k - 1) = convDen x (k - 1) := by
          rw [← GenContFract.cfDenSeq_cfDigit_eq_convDen hxIco, GenContFract.cfDenSeq_def,
            GenContFract.cfDenSeq_def]
          exact GenContFract.cfDen_congr fun j hj ↦ (hdig (j + 1) (by omega) (by omega)).symm
        rw [hden_eq] at hodd
        have hlt := hbd k hk1 hkn hodd
        have hpk : cfPartQuotNat x k = GenContFract.cfDigit x k := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
          exact (GenContFract.cfDigit_eq_cfPartQuotNat hxIco m).symm
        rw [hdig k hk1 hkn] at hpk; omega
      · rintro ⟨w, hw, hxc, hxIco, hirr⟩
        have hdig := (GenContFract.mem_cylinder_iff_of_irrational hxIco hirr
          (fun j _ _ ↦ hone_le w j)).mp hxc
        refine ⟨⟨hxIco, hirr⟩, fun k hk1 hkn hodd ↦ ?_⟩
        have hden_eq : GenContFract.cfDenSeq (wordSeq w) (k - 1) = convDen x (k - 1) := by
          rw [← GenContFract.cfDenSeq_cfDigit_eq_convDen hxIco, GenContFract.cfDenSeq_def,
            GenContFract.cfDenSeq_def]
          exact GenContFract.cfDen_congr fun j hj ↦ (hdig (j + 1) (by omega) (by omega)).symm
        rw [← hden_eq] at hodd
        have hpk : cfPartQuotNat x k = GenContFract.cfDigit x k := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
          exact (GenContFract.cfDigit_eq_cfPartQuotNat hxIco m).symm
        rw [hpk, hdig k hk1 hkn]; exact hw k hk1 hkn hodd
    have hsub_K2 : Bad (K + 2) ⊆ ⋃ w : Idx, Bad (K + 2) ∩ cylIrr w.1 := by
      intro x hx
      have hxK : x ∈ Bad K := ⟨hx.1, fun k hk1 hkK ↦ hx.2 k hk1 (by omega)⟩
      rw [hBad_eq] at hxK
      obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hxK
      exact Set.mem_iUnion.mpr ⟨w, hx, hw⟩
    have hterm_le : ∀ w : Idx,
        volume (Bad (K + 2) ∩ cylIrr w.1) ≤
          ENNReal.ofReal (1 - 1 / (M : ℝ)) * volume (cylIrr w.1) := fun w ↦ by
      by_cases hoddK : ¬ (2 ∣ GenContFract.cfDenSeq (wordSeq w.1) K)
      · have hsub : Bad (K + 2) ∩ cylIrr w.1 ⊆
            {x ∈ cylIrr w.1 | GenContFract.cfDigit x (K + 1) < M} := by
          intro x ⟨hxB, hxc, hxIco, hirr⟩
          refine ⟨⟨hxc, hxIco, hirr⟩, ?_⟩
          have hdig := (GenContFract.mem_cylinder_iff_of_irrational hxIco hirr
            (fun j _ _ ↦ hone_le w.1 j)).mp hxc
          have hden_eq : GenContFract.cfDenSeq (wordSeq w.1) K = convDen x K := by
            rw [← GenContFract.cfDenSeq_cfDigit_eq_convDen hxIco, GenContFract.cfDenSeq_def,
              GenContFract.cfDenSeq_def]
            exact GenContFract.cfDen_congr fun j hj ↦ (hdig (j + 1) (by omega) (by omega)).symm
          rw [GenContFract.cfDigit_eq_cfPartQuotNat hxIco K]
          exact hxB.2 (K + 1) (by omega) (by omega) (by simpa [hden_eq] using hoddK)
        exact (measure_mono hsub).trans (htail_bound w.1)
      · push Not at hoddK
        have hchild_odd : ∀ a : PosDigit,
            ¬ (2 ∣ GenContFract.cfDenSeq
              (wordSeq (Fin.snoc w.1 a : Fin (K + 1) → PosDigit)) (K + 1)) := fun a hdvd ↦ by
          let w' : Fin (K + 1) → PosDigit := Fin.snoc w.1 a
          have hseq_eq : ∀ j ≤ K, wordSeq w' j = wordSeq w.1 j := fun j hj ↦ by
            dsimp only [wordSeq]
            by_cases hj1 : 1 ≤ j
            · rw [dite_eq_left ⟨hj1, by omega⟩, dite_eq_left ⟨hj1, hj⟩]
              have hlt : j - 1 < K := by omega
              dsimp only [w']
              rw [show (⟨j - 1, by omega⟩ : Fin (K + 1)) = Fin.castSucc ⟨j - 1, hlt⟩ by ext; rfl,
                Fin.snoc_castSucc]
            · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          have hdenK : GenContFract.cfDenSeq (wordSeq w') K =
              GenContFract.cfDenSeq (wordSeq w.1) K := by
            rw [GenContFract.cfDenSeq_def, GenContFract.cfDenSeq_def]
            exact GenContFract.cfDen_congr fun j hj ↦ hseq_eq (j + 1) (by omega)
          have hcass := GenContFract.cfNumZeroPrev_mul_cfDenSeq_sub (wordSeq w') (K + 1)
          rw [GenContFract.cfDenPrev_succ, hdenK] at hcass
          have h1Z : (2 : ℤ) ∣ (GenContFract.cfDenSeq (wordSeq w') (K + 1) : ℤ) := by
            exact_mod_cast hdvd
          have h2Z : (2 : ℤ) ∣ (GenContFract.cfDenSeq (wordSeq w.1) K : ℤ) := by
            exact_mod_cast hoddK
          have hdvd_pow : (2 : ℤ) ∣ (-1 : ℤ) ^ (K + 1) := by
            rw [← hcass]; exact dvd_sub (dvd_mul_of_dvd_right h1Z _) (dvd_mul_of_dvd_right h2Z _)
          have hpm : (-1 : ℤ) ^ (K + 1) = 1 ∨ (-1 : ℤ) ^ (K + 1) = -1 := by
            rcases Nat.even_or_odd (K + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
            · left; rw [hm, ← two_mul, pow_mul]; norm_num
            · right; rw [hm, pow_add, pow_one, pow_mul]; norm_num
          rcases hpm with he | he <;> rw [he] at hdvd_pow <;> omega
        have hpart_w : cylIrr w.1 = ⋃ a : PosDigit, cylIrr (Fin.snoc w.1 a) := by
          ext x; simp only [Set.mem_iUnion, cylIrr, Set.mem_inter_iff]
          constructor
          · rintro ⟨hxc, hxIco, hirr⟩
            have hdig := (GenContFract.mem_cylinder_iff_of_irrational hxIco hirr
              (fun j _ _ ↦ hone_le w.1 j)).mp hxc
            have hpos : 1 ≤ GenContFract.cfDigit x (K + 1) := by
              rw [GenContFract.cfDigit_eq_cfPartQuotNat hxIco]
              exact one_le_cfPartQuotNat_succ hirr K
            let a : PosDigit := ⟨GenContFract.cfDigit x (K + 1), hpos⟩
            refine ⟨a, (GenContFract.mem_cylinder_iff_of_irrational hxIco hirr
              (fun j _ _ ↦ hone_le (Fin.snoc w.1 a) j)).mpr fun j hj1 hjd ↦ ?_, hxIco, hirr⟩
            dsimp only [wordSeq]; rw [dite_eq_left ⟨hj1, hjd⟩]
            by_cases hje : j = K + 1
            · subst hje
              rw [show (⟨K + 1 - 1, by omega⟩ : Fin (K + 1)) = Fin.last K by ext; simp,
                Fin.snoc_last]
            · have hlt : j - 1 < K := by omega
              rw [show (⟨j - 1, by omega⟩ : Fin (K + 1)) = Fin.castSucc ⟨j - 1, hlt⟩ by ext; rfl,
                Fin.snoc_castSucc]
              have hd := hdig j hj1 (by omega)
              dsimp only [wordSeq] at hd; rwa [dite_eq_left ⟨hj1, by omega⟩] at hd
          · rintro ⟨a, hxc, hxIco, hirr⟩
            have hdig := (GenContFract.mem_cylinder_iff_of_irrational hxIco hirr
              (fun j _ _ ↦ hone_le (Fin.snoc w.1 a) j)).mp hxc
            refine ⟨(GenContFract.mem_cylinder_iff_of_irrational hxIco hirr
              (fun j _ _ ↦ hone_le w.1 j)).mpr fun j hj1 hjd ↦ ?_, hxIco, hirr⟩
            have hd := hdig j hj1 (by omega)
            dsimp only [wordSeq] at hd ⊢
            rw [dite_eq_left ⟨hj1, by omega⟩] at hd; rw [dite_eq_left ⟨hj1, hjd⟩]
            rw [show (⟨j - 1, by omega⟩ : Fin (K + 1)) = Fin.castSucc ⟨j - 1, by omega⟩ by ext; rfl,
              Fin.snoc_castSucc] at hd
            exact hd
        have hdisj_a : Pairwise fun a₁ a₂ : PosDigit ↦
            Disjoint (cylIrr (Fin.snoc w.1 a₁)) (cylIrr (Fin.snoc w.1 a₂)) := fun a₁ a₂ hne ↦
          hcyl_disj (K + 1) fun h ↦ hne (by simpa using congrFun h (Fin.last K))
        have hsub_a : ∀ a : PosDigit,
            Bad (K + 2) ∩ cylIrr (Fin.snoc w.1 a) ⊆
              {x ∈ cylIrr (Fin.snoc w.1 a) | GenContFract.cfDigit x (K + 2) < M} := by
          intro a x ⟨hxB, hxc, hxIco, hirr⟩
          refine ⟨⟨hxc, hxIco, hirr⟩, ?_⟩
          have hdig := (GenContFract.mem_cylinder_iff_of_irrational hxIco hirr
            (fun j _ _ ↦ hone_le (Fin.snoc w.1 a) j)).mp hxc
          have hden_eq : GenContFract.cfDenSeq (wordSeq (Fin.snoc w.1 a)) (K + 1) =
              convDen x (K + 1) := by
            rw [← GenContFract.cfDenSeq_cfDigit_eq_convDen hxIco, GenContFract.cfDenSeq_def,
              GenContFract.cfDenSeq_def]
            exact GenContFract.cfDen_congr fun j hj ↦ (hdig (j + 1) (by omega) (by omega)).symm
          rw [GenContFract.cfDigit_eq_cfPartQuotNat hxIco (K + 1)]
          exact hxB.2 (K + 2) (by omega) le_rfl (by simpa [hden_eq] using hchild_odd a)
        calc volume (Bad (K + 2) ∩ cylIrr w.1)
            ≤ ∑' a : PosDigit, volume (Bad (K + 2) ∩ cylIrr (Fin.snoc w.1 a)) := by
              rw [hpart_w, Set.inter_iUnion]; exact measure_iUnion_le _
          _ ≤ ∑' a : PosDigit,
                ENNReal.ofReal (1 - 1 / (M : ℝ)) * volume (cylIrr (Fin.snoc w.1 a)) :=
              tsum_le_tsum fun a ↦ (measure_mono (hsub_a a)).trans (htail_bound (Fin.snoc w.1 a))
          _ = ENNReal.ofReal (1 - 1 / (M : ℝ)) * volume (cylIrr w.1) := by
              rw [ENNReal.tsum_mul_left, ← measure_iUnion hdisj_a (fun a ↦ hcyl_meas _), ← hpart_w]
    calc volume (Bad (K + 2))
        ≤ ∑' w : Idx, volume (Bad (K + 2) ∩ cylIrr w.1) :=
          (measure_mono hsub_K2).trans (measure_iUnion_le _)
      _ ≤ ∑' w : Idx, ENNReal.ofReal (1 - 1 / (M : ℝ)) * volume (cylIrr w.1) :=
          tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (1 - 1 / (M : ℝ)) * volume (Bad K) := by
          rw [ENNReal.tsum_mul_left, hBad_eq,
            ← measure_iUnion (fun w₁ w₂ hne ↦ hcyl_disj K (Subtype.coe_ne_coe.mpr hne))
              (fun w ↦ hcyl_meas w.1)]
  have hBad_pow : ∀ m : ℕ, volume (Bad (2 * m)) ≤ (ENNReal.ofReal (1 - 1 / (M : ℝ))) ^ m := by
    intro m; induction m with
    | zero =>
      rw [Nat.mul_zero, pow_zero]
      refine (measure_mono (s := Bad 0) (t := Set.Ico (0 : ℝ) 1) fun _ hx ↦ hx.1.1).trans ?_
      rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_succ']
      exact (hBad_step (2 * m)).trans (mul_le_mul_right ih _)
  have hBadAll_null :
      volume
        {x ∈ unitIrr | ∀ k, 1 ≤ k → ¬ (2 ∣ convDen x (k - 1)) → cfPartQuotNat x k < M} = 0 := by
    have hlt1 : 1 - 1 / (M : ℝ) < 1 := by
      have : (0 : ℝ) < 1 / (M : ℝ) := by positivity
      linarith
    have hnn : 0 ≤ 1 - 1 / (M : ℝ) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith [(div_le_one (by positivity : (0 : ℝ) < (M : ℝ))).mpr hM1]
    have ht0 : Tendsto (fun m : ℕ ↦ (ENNReal.ofReal (1 - 1 / (M : ℝ))) ^ m) atTop (𝓝 0) := by
      have hof := (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1)
      rw [ENNReal.ofReal_zero] at hof
      exact hof.congr fun m ↦ ENNReal.ofReal_pow hnn m
    refine bot_unique <| ge_of_tendsto' ht0 fun m ↦ ?_
    have hsub_m : {x ∈ unitIrr | ∀ k, 1 ≤ k → ¬ (2 ∣ convDen x (k - 1)) → cfPartQuotNat x k < M} ⊆
        Bad (2 * m) := fun x ⟨hxu, hall⟩ ↦ ⟨hxu, fun k hk1 _ hodd ↦ hall k hk1 hodd⟩
    exact (measure_mono hsub_m).trans (hBad_pow m)
  rw [ae_restrict_iff' measurableSet_Ico, ae_iff]
  have hsub : {α : ℝ | ¬ (α ∈ Set.Ico (0 : ℝ) 1 →
      Irrational α ∧ ∃ k : ℕ, 1 ≤ k ∧ M ≤ cfPartQuotNat α k ∧ ¬ (2 ∣ convDen α (k - 1)))} ⊆
      Set.range (Rat.cast : ℚ → ℝ) ∪
        {x ∈ unitIrr | ∀ k, 1 ≤ k → ¬ (2 ∣ convDen x (k - 1)) → cfPartQuotNat x k < M} := by
    intro α hα
    simp only [Set.mem_ofPred_eq, Classical.not_imp, not_and, not_exists] at hα
    by_cases hirr : Irrational α
    · right
      refine ⟨⟨hα.1, hirr⟩, fun k hk1 hodd ↦ ?_⟩
      by_contra hge; push Not at hge
      exact hα.2 hirr k hk1 hge hodd
    · left; by_contra hnotq; exact hirr fun hq ↦ hnotq hq
  exact measure_mono_null hsub (measure_union_null hrat_null hBadAll_null)

/-- **Counterexample to boundedness of the prefix-sum step–sawtooth remainder**: for the piecewise
smooth rational-breakpoint observable `f(t) = 1_{[1/4, 1/2)}({t})` with breakpoints
`x = ![1/4, 1/2]` and jumps `A = ![-1, 1]`, the prefix-sum model `literalRatDiscModelFun` yields
`S_N(f, α, 0) - S_N(g, α, 0) = S_N(1_{[0, 1/2)}({·}), α, 0)`, which is unbounded in `N` for
Lebesgue-almost every `α ∈ [0, 1)`. -/
theorem not_periodicBirkhoffSum_sub_literalModel_bdd :
    ∃ (f : ℝ → ℝ) (ν : ℕ) (x : Fin ν → ℚ) (h : ℝ → ℝ),
      HasRatBreakDecomp f x h ∧
      (∀ i : Fin ν, breakJump f x i ≠ 0) ∧
      ∀ᵐ α ∂volume.restrict (Set.Ico (0 : ℝ) 1),
        ∀ C : ℝ, ∃ N : ℕ,
          C < |periodicBirkhoffSum f α 0 N -
            periodicBirkhoffSum (literalRatDiscModelFun x (breakJump f x)) α 0 N| := by
  let f : ℝ → ℝ := fun t ↦ (Set.Ico (1 / 4 : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ) (Int.fract t)
  let x : Fin 2 → ℚ := ![1 / 4, 1 / 2]
  have hx_mono : StrictMono x := fun i j hij ↦ by
    (fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢); norm_num
  have hx_mem : ∀ i : Fin 2, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1 := fun i ↦ by
    fin_cases i <;> (simp [x]; norm_num)
  have hL0 : Tendsto f (𝓝[<] (x 0 : ℝ)) (𝓝 0) := by
    simpa [f, x] using indicator_Ico_tendsto_left_left (a := (1 / 4 : ℝ)) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  have hR0 : Tendsto f (𝓝[>] (x 0 : ℝ)) (𝓝 1) := by
    simpa [f, x] using indicator_Ico_tendsto_right_left (a := (1 / 4 : ℝ)) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  have hL1 : Tendsto f (𝓝[<] (x 1 : ℝ)) (𝓝 1) := by
    simpa [f, x] using indicator_Ico_tendsto_left_right (a := (1 / 4 : ℝ)) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  have hR1 : Tendsto f (𝓝[>] (x 1 : ℝ)) (𝓝 0) := by
    simpa [f, x] using indicator_Ico_tendsto_right_right (a := (1 / 4 : ℝ)) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  have hA0 : breakJump f x 0 = -1 := by rw [breakJump_def, jumpAt_eq_of_tendsto hL0 hR0]; norm_num
  have hA1 : breakJump f x 1 = 1 := by rw [breakJump_def, jumpAt_eq_of_tendsto hL1 hR1]; norm_num
  have hf_hd : ∀ t ∈ Set.Ico (0 : ℝ) 1, (∀ i : Fin 2, t ≠ (x i : ℝ)) → HasDerivAt f 0 t :=
    fun t ht hne ↦ indicator_Ico_hasDerivAt_of_ne (by norm_num) (by norm_num) (by norm_num) ht
      (by simpa [x] using hne 0) (by simpa [x] using hne 1)
  have hdecomp : HasRatBreakDecomp f x (fun _ ↦ 0) :=
    ⟨fun t ↦ by simp [f], by omega, hx_mono, hx_mem,
      fun t ht hne ↦ (hf_hd t ht hne).differentiableAt,
      boundedVariationOn_zero_fun _, fun t ht hne ↦ (hf_hd t ht hne).deriv, 0, 0, 1, hL0, hR0,
      by norm_num⟩
  have hglit_eq : ∀ t : ℝ, literalRatDiscModelFun x (breakJump f x) t =
      -(Set.Ico (0 : ℝ) (1 / 4)).indicator (1 : ℝ → ℝ) (Int.fract t) + 1 / 4 := fun t ↦ by
    rw [literalRatDiscModelFun_def, Fin.sum_univ_two, Fin.sum_univ_two, hA0, hA1]
    have hf0 : Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} := by decide
    have hf1 : Finset.univ.filter (· ≤ (1 : Fin 2)) = {0, 1} := by decide
    rw [hf0, hf1, Finset.sum_singleton, Finset.sum_pair (by decide), hA0, hA1,
      coe_ratBreakPrev, coe_ratBreakPrev]
    simp [x]; ring
  have hS_diff : ∀ (α : ℝ) (N : ℕ),
      periodicBirkhoffSum f α 0 N -
          periodicBirkhoffSum (literalRatDiscModelFun x (breakJump f x)) α 0 N =
        periodicBirkhoffSum
          (fun t ↦ (Set.Ico (0 : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ) (Int.fract t)) α 0 N := by
    intro α N
    rw [← periodicBirkhoffSum_sub_fun hdecomp.integrableOn_Ico
      (integrableOn_literalRatDiscModelFun_Ico x (breakJump f x))]
    have hfun : (fun t ↦ f t - literalRatDiscModelFun x (breakJump f x) t) =
        fun t ↦ (Set.Ico (0 : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ) (Int.fract t) - 1 / 4 := by
      ext t; rw [hglit_eq t]
      have hdisj : Disjoint (Set.Ico (0 : ℝ) (1 / 4)) (Set.Ico (1 / 4 : ℝ) (1 / 2)) :=
        Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by linarith [hz1.2, hz2.1]
      have hind := congrFun (Set.indicator_union_of_disjoint hdisj (1 : ℝ → ℝ)) (Int.fract t)
      rw [Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)] at hind
      dsimp only [f]; linarith
    rw [hfun, periodicBirkhoffSum_sub_fun (integrableOn_indicator_Ico_fract _ _)
      (integrableOn_const (hs := by simp)), periodicBirkhoffSum_const, sub_zero]
  refine ⟨f, 2, x, fun _ ↦ 0, hdecomp, fun i ↦ by fin_cases i <;> simp [hA0, hA1], ?_⟩
  have hae_all : ∀ᵐ α ∂volume.restrict (Set.Ico (0 : ℝ) 1),
      ∀ M : ℕ, Irrational α ∧
        ∃ k : ℕ, 1 ≤ k ∧ (M + 1) ≤ cfPartQuotNat α k ∧ ¬ (2 ∣ convDen α (k - 1)) :=
    ae_all_iff.mpr fun M ↦ ae_restrict_Ico_exists_large_cfPartQuot_odd_convDen (M + 1) (by omega)
  filter_upwards [hae_all] with α hα C
  let b : ℕ := max 1 (Nat.ceil (2 * (|C| + 1)))
  obtain ⟨hirr, k, hk1, hak, hodd⟩ := hα (4 * b)
  have hb_le : (b : ℝ) ≤ (cfPartQuotNat α k : ℝ) / (2 * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) := by
    have h4b : (4 * b : ℝ) ≤ (cfPartQuotNat α k : ℝ) := by
      exact_mod_cast (by omega : 4 * b ≤ cfPartQuotNat α k)
    linarith
  have heval := periodicBirkhoffSum_indicator_rat_Ico_mul_convDen (r₁ := 0) (s₁ := 1) (r₂ := 1)
    (s₂ := 2) hirr (by omega) (by omega) (by decide) (by decide) (by norm_num) (by norm_num)
    hk1 hb_le
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_div, one_div, zero_mul,
    Int.fract_zero, one_dvd, hodd, and_false, ↓reduceIte, sub_zero] at heval
  have hfr_half : Int.fract ((2 : ℝ)⁻¹ * (convDen α (k - 1) : ℝ)) = 1 / 2 := by
    have hne0 : convDen α (k - 1) % 2 ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hodd
    have hdiv : convDen α (k - 1) = 2 * (convDen α (k - 1) / 2) + 1 := by omega
    have hcast : (convDen α (k - 1) : ℝ) = 2 * ((convDen α (k - 1) / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hdiv
    have heq : (2 : ℝ)⁻¹ * (convDen α (k - 1) : ℝ) =
        (((convDen α (k - 1) / 2 : ℕ) : ℤ) : ℝ) + 1 / 2 := by
      rw [hcast, Int.cast_natCast]; ring
    rw [heq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
  rw [hfr_half] at heval
  refine ⟨b * convDen α (k - 1), ?_⟩
  rw [hS_diff α (b * convDen α (k - 1))]
  have hcast_eq : (fun t ↦ (Set.Ico (0 : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ) (Int.fract t)) =
      fun t ↦ (Set.Ico (0 : ℝ) (2 : ℝ)⁻¹).indicator (1 : ℝ → ℝ) (Int.fract t) := by
    ext t; norm_num
  rw [hcast_eq, heval]
  have habs_val :
      |(b : ℝ) * (0 + (if Odd k ∧ True then (1 : ℝ) else 0) - 1 / 2)| = (b : ℝ) / 2 := by
    by_cases hk : Odd k
    · rw [ite_eq_left ⟨hk, trivial⟩, show (0 : ℝ) + 1 - 1 / 2 = 1 / 2 by ring, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg b), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    · rw [ite_eq_right (fun h ↦ hk h.1), show (0 : ℝ) + 0 - 1 / 2 = -(1 / 2) by ring, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg b), abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
  rw [habs_val]
  have hb_ge : 2 * (|C| + 1) ≤ (b : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (2 * (|C| + 1))))
  linarith [le_abs_self C]

/-- **Prefix-sum versus tail-sum jump moments on the `1/2`-discrepancy observable**: for
`f(t) = 1_{[0, 1/2)}({t}) - 1_{[1/2, 1)}({t})` (`x = ![0, 1/2]`), both `totalBreakJump f x = 0`
and `meanJumpMoment f x = 0` vanish, whereas the tail-sum moment satisfies
`tailJumpMoment f x = 1 ≠ 0`. -/
theorem ralston_half_discrepancy_moments :
    let f : ℝ → ℝ := fun t ↦
      (Set.Ico (0 : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ) (Int.fract t) -
        (Set.Ico (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℝ) (Int.fract t)
    let x : Fin 2 → ℚ := ![0, 1 / 2]
    HasRatBreakDecomp f x (fun _ ↦ 0) ∧
      breakJump f x 0 = -2 ∧ breakJump f x 1 = 2 ∧
      totalBreakJump f x = 0 ∧ meanJumpMoment f x = 0 ∧ tailJumpMoment f x = 1 := by
  intro f x
  have hfun : f = fun t ↦
      2 * (Set.Ico (0 : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ) (Int.fract t) - 1 := by
    ext t; dsimp only [f]
    by_cases hlt : Int.fract t < 1 / 2
    · rw [Set.indicator_of_mem (⟨Int.fract_nonneg t, hlt⟩ : Int.fract t ∈ Set.Ico 0 (1 / 2)),
        Set.indicator_of_notMem (fun (hm : Int.fract t ∈ Set.Ico (1 / 2) 1) ↦ not_le.mpr hlt hm.1),
        Pi.one_apply]; ring
    · rw [Set.indicator_of_notMem (fun (hm : Int.fract t ∈ Set.Ico 0 (1 / 2)) ↦ hlt hm.2),
        Set.indicator_of_mem
          (⟨not_lt.mp hlt, Int.fract_lt_one t⟩ : Int.fract t ∈ Set.Ico (1 / 2) 1),
        Pi.one_apply]; ring
  have hx_mono : StrictMono x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hx_mem : ∀ i : Fin 2, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1 := fun i ↦ by
    (fin_cases i <;> simp [x]); norm_num
  have hL0 : Tendsto f (𝓝[<] (x 0 : ℝ)) (𝓝 (-1)) := by
    rw [hfun]
    have h0 := (indicator_Ico_zero_tendsto_left (b := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2
    simpa [x] using h0.sub tendsto_const_nhds
  have hR0 : Tendsto f (𝓝[>] (x 0 : ℝ)) (𝓝 1) := by
    have hsub : Tendsto (fun t ↦
        2 * (Set.Ico (0 : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ) (Int.fract t) - 1)
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * 1 - 1)) :=
      ((indicator_Ico_tendsto_right_left (a := (0 : ℝ)) (b := 1 / 2) le_rfl (by norm_num)
        (by norm_num)).const_mul 2).sub tendsto_const_nhds
    rw [hfun, show (x 0 : ℝ) = 0 by simp [x]]
    simpa only [mul_one, show (2 : ℝ) - 1 = 1 by norm_num] using hsub
  have hL1 : Tendsto f (𝓝[<] (x 1 : ℝ)) (𝓝 1) := by
    have hsub : Tendsto (fun t ↦
        2 * (Set.Ico (0 : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ) (Int.fract t) - 1)
        (𝓝[<] (1 / 2 : ℝ)) (𝓝 (2 * 1 - 1)) :=
      ((indicator_Ico_tendsto_left_right (a := (0 : ℝ)) (b := 1 / 2) le_rfl (by norm_num)
        (by norm_num)).const_mul 2).sub tendsto_const_nhds
    rw [hfun, show (x 1 : ℝ) = 1 / 2 by simp [x]]
    simpa only [mul_one, show (2 : ℝ) - 1 = 1 by norm_num] using hsub
  have hR1 : Tendsto f (𝓝[>] (x 1 : ℝ)) (𝓝 (-1)) := by
    rw [hfun]
    have h0 := (indicator_Ico_tendsto_right_right (a := (0 : ℝ)) (b := 1 / 2) le_rfl (by norm_num)
      (by norm_num)).const_mul 2
    simpa [x] using h0.sub tendsto_const_nhds
  have hA0 : breakJump f x 0 = -2 := by rw [breakJump_def, jumpAt_eq_of_tendsto hL0 hR0]; norm_num
  have hA1 : breakJump f x 1 = 2 := by rw [breakJump_def, jumpAt_eq_of_tendsto hL1 hR1]; norm_num
  have hf_hd : ∀ t ∈ Set.Ico (0 : ℝ) 1, (∀ i : Fin 2, t ≠ (x i : ℝ)) → HasDerivAt f 0 t :=
    fun t ht hne ↦ by
      rw [hfun]
      have hd := (indicator_Ico_zero_hasDerivAt_of_ne (b := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num) ht (by simpa [x] using hne 0) (by simpa [x] using hne 1)).const_mul 2
      simpa using hd.sub_const (1 : ℝ)
  have hdecomp : HasRatBreakDecomp f x (fun _ ↦ 0) :=
    ⟨fun t ↦ by simp [f], by omega, hx_mono, hx_mem,
      fun t ht hne ↦ (hf_hd t ht hne).differentiableAt,
      boundedVariationOn_zero_fun _, fun t ht hne ↦ (hf_hd t ht hne).deriv, 0, -1, 1, hL0, hR0,
      by norm_num⟩
  have htot : totalBreakJump f x = 0 := by
    rw [totalBreakJump_def, Fin.sum_univ_two, hA0, hA1]; norm_num
  have hmean : meanJumpMoment f x = 0 := by
    rw [meanJumpMoment_def, Fin.sum_univ_two]
    have hc0 : cumBreakJump f x 0 = -2 := by
      rw [cumBreakJump_def, show Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} by decide,
        Finset.sum_singleton, hA0]
    have hc1 : cumBreakJump f x 1 = 0 := by
      rw [cumBreakJump_def, show Finset.univ.filter (· ≤ (1 : Fin 2)) = {0, 1} by decide,
        Finset.sum_pair (by decide), hA0, hA1]; norm_num
    rw [hc0, hc1]; simp [x]
  have htail : tailJumpMoment f x = 1 := by
    rw [tailJumpMoment_eq_sum_breakJump_mul, Fin.sum_univ_two, hA0, hA1]; simp [x]
  exact ⟨hdecomp, hA0, hA1, htot, hmean, htail⟩

private lemma shiftedRatBreaks_eq_of_image_eq {ν : ℕ} {x y : Fin ν → ℚ} (hx : StrictMono x)
    (hy : StrictMono y) (himg : Finset.univ.image x = Finset.univ.image y) : x = y := by
  have hcard : (Finset.univ.image y).card = ν := by
    rw [Finset.card_image_of_injective _ hy.injective, Finset.card_fin]
  have h1 := Finset.orderEmbOfFin_unique (s := Finset.univ.image y) hcard (f := x)
    (fun i ↦ by rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) hx
  have h2 := Finset.orderEmbOfFin_unique (s := Finset.univ.image y) hcard (f := y)
    (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hy
  exact h1.trans h2.symm

private lemma fract_rat_eq_sub_int (q : ℚ) (m : ℤ) (h0 : 0 ≤ q - m) (h1 : q - m < 1) :
    Int.fract q = q - m :=
  Int.fract_eq_iff.mpr ⟨h0, h1, ⟨m, by ring⟩⟩

/-- **Counterexample to rational-translation invariance of `meanJumpMoment ≠ 0`**: the
`1/2`-discrepancy function `f(t) = 1_{[0, 1/2)}({t}) - 1_{[1/2, 1)}({t})` translated by
`y = 1 / 4` satisfies `meanJumpMoment ≠ 0` (`= 1 / 2`), whereas shifting back by `y = 3 / 4`
recovers `f` with `totalBreakJump = 0` and `meanJumpMoment = 0`. -/
theorem not_translationInvariant_aiciCondition :
    ∃ (f : ℝ → ℝ) (ν : ℕ) (x : Fin ν → ℚ) (h : ℝ → ℝ) (y : ℚ),
      HasRatBreakDecomp f x h ∧
      (0 : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) < 1 ∧
      (totalBreakJump f x ≠ 0 ∨ meanJumpMoment f x ≠ 0) ∧
      totalBreakJump (fun t ↦ f (t + (y : ℝ))) (shiftedRatBreaks x y) = 0 ∧
      meanJumpMoment (fun t ↦ f (t + (y : ℝ))) (shiftedRatBreaks x y) = 0 := by
  let f₀ : ℝ → ℝ := fun t ↦
    (Set.Ico (0 : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ) (Int.fract t) -
      (Set.Ico (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℝ) (Int.fract t)
  let x₀ : Fin 2 → ℚ := ![0, 1 / 2]
  obtain ⟨hdecomp₀, hA0, hA1, htot₀, hmean₀, _⟩ := ralston_half_discrepancy_moments
  change HasRatBreakDecomp f₀ x₀ (fun _ ↦ 0) at hdecomp₀
  let f : ℝ → ℝ := fun t ↦ f₀ (t + ((1 / 4 : ℚ) : ℝ))
  let x : Fin 2 → ℚ := shiftedRatBreaks x₀ (1 / 4)
  have hdecomp : HasRatBreakDecomp f x (fun _ ↦ 0) := hdecomp₀.translate_rat (1 / 4)
  have hx_eq : x = ![1 / 4, 3 / 4] := by
    refine shiftedRatBreaks_eq_of_image_eq hdecomp.2.2.1 (fun i j hij ↦ by
      (fin_cases i <;> fin_cases j <;> simp at hij ⊢); norm_num) ?_
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    let σ := Tuple.sort fun j : Fin 2 ↦ Int.fract (x₀ j - (1 / 4 : ℚ))
    have h0 : Int.fract (x₀ 0 - (1 / 4 : ℚ)) = 3 / 4 := by
      rw [show x₀ 0 = 0 by simp [x₀]]
      exact (fract_rat_eq_sub_int (0 - 1 / 4) (-1) (by norm_num) (by norm_num)).trans (by norm_num)
    have h1 : Int.fract (x₀ 1 - (1 / 4 : ℚ)) = 1 / 4 := by
      rw [show x₀ 1 = 1 / 2 by simp [x₀]]
      exact (fract_rat_eq_sub_int (1 / 2 - 1 / 4) 0 (by norm_num) (by norm_num)).trans (by norm_num)
    constructor
    · rintro ⟨i, rfl⟩
      rw [show x i = Int.fract (x₀ (σ i) - (1 / 4 : ℚ)) from rfl]
      rcases Fin.exists_fin_two.mp ⟨σ i, rfl⟩ with hσ | hσ
      · exact ⟨1, by rw [hσ, h0]; simp⟩
      · exact ⟨0, by rw [hσ, h1]; simp⟩
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact ⟨σ.symm 1, by
          rw [show x (σ.symm 1) = Int.fract (x₀ (σ (σ.symm 1)) - (1 / 4 : ℚ)) from rfl,
            Equiv.apply_symm_apply, h1]; simp⟩
      · exact ⟨σ.symm 0, by
          rw [show x (σ.symm 0) = Int.fract (x₀ (σ (σ.symm 0)) - (1 / 4 : ℚ)) from rfl,
            Equiv.apply_symm_apply, h0]; simp⟩
  have hf_shift_back : (fun t ↦ f (t + ((3 / 4 : ℚ) : ℝ))) = f₀ := by
    ext t; dsimp only [f]
    rw [show t + ((3 / 4 : ℚ) : ℝ) + ((1 / 4 : ℚ) : ℝ) = t + 1 by push_cast; ring]
    exact hdecomp₀.1 t
  have hx_shift_back : shiftedRatBreaks x (3 / 4) = x₀ := by
    refine shiftedRatBreaks_eq_of_image_eq (hdecomp.translate_rat (3 / 4)).2.2.1 hdecomp₀.2.2.1 ?_
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    let σ := Tuple.sort fun j : Fin 2 ↦ Int.fract (x j - (3 / 4 : ℚ))
    have h0 : Int.fract (x 0 - (3 / 4 : ℚ)) = 1 / 2 := by
      rw [hx_eq]; exact (fract_rat_eq_sub_int (1 / 4 - 3 / 4) (-1) (by norm_num)
        (by norm_num)).trans (by norm_num)
    have h1 : Int.fract (x 1 - (3 / 4 : ℚ)) = 0 := by
      rw [hx_eq]; exact (fract_rat_eq_sub_int (3 / 4 - 3 / 4) 0 (by norm_num)
        (by norm_num)).trans (by norm_num)
    constructor
    · rintro ⟨i, rfl⟩
      rw [show shiftedRatBreaks x (3 / 4) i = Int.fract (x (σ i) - (3 / 4 : ℚ)) from rfl]
      rcases Fin.exists_fin_two.mp ⟨σ i, rfl⟩ with hσ | hσ
      · exact ⟨1, by rw [hσ, h0]; simp [x₀]⟩
      · exact ⟨0, by rw [hσ, h1]; simp [x₀]⟩
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact ⟨σ.symm 1, by
          rw [show shiftedRatBreaks x (3 / 4) (σ.symm 1) =
              Int.fract (x (σ (σ.symm 1)) - (3 / 4 : ℚ)) from rfl,
            Equiv.apply_symm_apply, h1]; simp [x₀]⟩
      · exact ⟨σ.symm 0, by
          rw [show shiftedRatBreaks x (3 / 4) (σ.symm 0) =
              Int.fract (x (σ (σ.symm 0)) - (3 / 4 : ℚ)) from rfl,
            Equiv.apply_symm_apply, h0]; simp [x₀]⟩
  have hB0 : breakJump f x 0 = 2 := by
    rw [breakJump_def, hx_eq, show ((![1 / 4, 3 / 4] : Fin 2 → ℚ) 0 : ℝ) = (1 / 4 : ℝ) by simp,
      show f = fun t ↦ f₀ (t + ((1 / 4 : ℚ) : ℝ)) from rfl, jumpAt_translate,
      show (1 / 4 : ℝ) + ((1 / 4 : ℚ) : ℝ) = (x₀ 1 : ℝ) by simp [x₀]; norm_num]
    exact hA1
  have hB1 : breakJump f x 1 = -2 := by
    rw [breakJump_def, hx_eq, show ((![1 / 4, 3 / 4] : Fin 2 → ℚ) 1 : ℝ) = (3 / 4 : ℝ) by simp,
      show f = fun t ↦ f₀ (t + ((1 / 4 : ℚ) : ℝ)) from rfl, jumpAt_translate,
      show (3 / 4 : ℝ) + ((1 / 4 : ℚ) : ℝ) = (x₀ 0 : ℝ) + ((1 : ℤ) : ℝ) by simp [x₀]; norm_num,
      jumpAt_add_int hdecomp₀.1]
    exact hA0
  have hmean_ne : meanJumpMoment f x ≠ 0 := by
    rw [meanJumpMoment_def, Fin.sum_univ_two]
    have hc0 : cumBreakJump f x 0 = 2 := by
      rw [cumBreakJump_def, show Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} by decide,
        Finset.sum_singleton, hB0]
    have hc1 : cumBreakJump f x 1 = 0 := by
      rw [cumBreakJump_def, show Finset.univ.filter (· ≤ (1 : Fin 2)) = {0, 1} by decide,
        Finset.sum_pair (by decide), hB0, hB1]; norm_num
    rw [hc0, hc1, hx_eq]; simp
  refine ⟨f, 2, x, fun _ ↦ 0, 3 / 4, hdecomp, by norm_num, by norm_num, Or.inr hmean_ne, ?_, ?_⟩
  · rw [hf_shift_back, hx_shift_back]; exact htot₀
  · rw [hf_shift_back, hx_shift_back]; exact hmean₀

/-- **Counterexample to rational-translation invariance of `tailJumpMoment ≠ 0`** (`ν = 3`): for
`f(t) = 1_{[1/4, 1/2)}({t}) - 1_{[1/2, 3/4)}({t})` (`x = ![1/4, 1/2, 3/4]`, `A = ![-1, 2, -1]`),
translating by `y = 3 / 8` gives `tailJumpMoment f_{3/8} = -1 ≠ 0`, while shifting back by `5 / 8`
gives `totalBreakJump f = 0` and `tailJumpMoment f = 0`. -/
theorem not_translationInvariant_tailMomentCondition :
    ∃ (f : ℝ → ℝ) (ν : ℕ) (x : Fin ν → ℚ) (h : ℝ → ℝ) (y : ℚ),
      HasRatBreakDecomp f x h ∧
      (0 : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) < 1 ∧
      (totalBreakJump f x ≠ 0 ∨ tailJumpMoment f x ≠ 0) ∧
      totalBreakJump (fun t ↦ f (t + (y : ℝ))) (shiftedRatBreaks x y) = 0 ∧
      tailJumpMoment (fun t ↦ f (t + (y : ℝ))) (shiftedRatBreaks x y) = 0 := by
  let f₀ : ℝ → ℝ := fun t ↦
    (Set.Ico (1 / 4 : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ) (Int.fract t) -
      (Set.Ico (1 / 2 : ℝ) (3 / 4)).indicator (1 : ℝ → ℝ) (Int.fract t)
  let x₀ : Fin 3 → ℚ := ![1 / 4, 1 / 2, 3 / 4]
  have hx₀_mono : StrictMono x₀ := fun i j hij ↦ by
    (fin_cases i <;> fin_cases j <;> simp [x₀] at hij ⊢) <;> norm_num
  have hx₀_mem : ∀ i : Fin 3, (0 : ℝ) ≤ (x₀ i : ℝ) ∧ (x₀ i : ℝ) < 1 := fun i ↦ by
    fin_cases i <;> (simp [x₀]; norm_num)
  have hf₀_per : Function.Periodic f₀ 1 := fun t ↦ by simp [f₀]
  have hcont_at : ∀ {a b t : ℝ}, 0 ≤ a → a < b → b < 1 → t ∈ Set.Ico (0 : ℝ) 1 →
      t ≠ a → t ≠ b → ContinuousAt (fun u ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract u)) t :=
    fun ha hab hb ht hta htb ↦ (indicator_Ico_hasDerivAt_of_ne ha hab hb ht hta htb).continuousAt
  have h0_at_q : ∀ {a b t : ℝ}, 0 ≤ a → a < b → b < 1 → t ∈ Set.Ico (0 : ℝ) 1 →
      t ∉ Set.Ico a b → t ≠ a → t ≠ b →
      Tendsto (fun u ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract u)) (𝓝 t) (𝓝 0) := by
    intro a b t ha hab hb ht hnot hta htb
    have hc := (hcont_at ha hab hb ht hta htb).tendsto
    have hv : (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract t) = 0 := by
      rw [Int.fract_eq_self.mpr ht, Set.indicator_of_notMem hnot]
    rwa [hv] at hc
  have hL0 : Tendsto f₀ (𝓝[<] (x₀ 0 : ℝ)) (𝓝 0) := by
    have h1 := indicator_Ico_tendsto_left_left (a := (1 / 4 : ℝ)) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have h2 : Tendsto (fun u ↦ (Set.Ico (1 / 2 : ℝ) (3 / 4)).indicator (1 : ℝ → ℝ) (Int.fract u))
        (𝓝[<] (1 / 4 : ℝ)) (𝓝 0) :=
      (h0_at_q (a := (1 / 2 : ℝ)) (b := 3 / 4) (t := 1 / 4) (by norm_num) (by norm_num)
        (by norm_num) ⟨by norm_num, by norm_num⟩ (by simp; norm_num) (by norm_num)
        (by norm_num)).mono_left nhdsWithin_le_nhds
    simpa [f₀, x₀] using h1.sub h2
  have hR0 : Tendsto f₀ (𝓝[>] (x₀ 0 : ℝ)) (𝓝 1) := by
    have h1 := indicator_Ico_tendsto_right_left (a := (1 / 4 : ℝ)) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have h2 : Tendsto (fun u ↦ (Set.Ico (1 / 2 : ℝ) (3 / 4)).indicator (1 : ℝ → ℝ) (Int.fract u))
        (𝓝[>] (1 / 4 : ℝ)) (𝓝 0) :=
      (h0_at_q (a := (1 / 2 : ℝ)) (b := 3 / 4) (t := 1 / 4) (by norm_num) (by norm_num)
        (by norm_num) ⟨by norm_num, by norm_num⟩ (by simp; norm_num) (by norm_num)
        (by norm_num)).mono_left nhdsWithin_le_nhds
    simpa [f₀, x₀] using h1.sub h2
  have hL1 : Tendsto f₀ (𝓝[<] (x₀ 1 : ℝ)) (𝓝 1) := by
    simpa [f₀, x₀] using (indicator_Ico_tendsto_left_right (a := (1 / 4 : ℝ)) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)).sub
      (indicator_Ico_tendsto_left_left (a := (1 / 2 : ℝ)) (b := 3 / 4) (by norm_num) (by norm_num)
        (by norm_num))
  have hR1 : Tendsto f₀ (𝓝[>] (x₀ 1 : ℝ)) (𝓝 (-1)) := by
    simpa [f₀, x₀] using (indicator_Ico_tendsto_right_right (a := (1 / 4 : ℝ)) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)).sub
      (indicator_Ico_tendsto_right_left (a := (1 / 2 : ℝ)) (b := 3 / 4) (by norm_num) (by norm_num)
        (by norm_num))
  have hL2 : Tendsto f₀ (𝓝[<] (x₀ 2 : ℝ)) (𝓝 (-1)) := by
    have h1 : Tendsto (fun u ↦ (Set.Ico (1 / 4 : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ) (Int.fract u))
        (𝓝[<] (3 / 4 : ℝ)) (𝓝 0) :=
      (h0_at_q (a := (1 / 4 : ℝ)) (b := 1 / 2) (t := 3 / 4) (by norm_num) (by norm_num)
        (by norm_num) ⟨by norm_num, by norm_num⟩ (by simp; norm_num) (by norm_num)
        (by norm_num)).mono_left nhdsWithin_le_nhds
    have h2 := indicator_Ico_tendsto_left_right (a := (1 / 2 : ℝ)) (b := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num)
    simpa [f₀, x₀] using h1.sub h2
  have hR2 : Tendsto f₀ (𝓝[>] (x₀ 2 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun u ↦ (Set.Ico (1 / 4 : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ) (Int.fract u))
        (𝓝[>] (3 / 4 : ℝ)) (𝓝 0) :=
      (h0_at_q (a := (1 / 4 : ℝ)) (b := 1 / 2) (t := 3 / 4) (by norm_num) (by norm_num)
        (by norm_num) ⟨by norm_num, by norm_num⟩ (by simp; norm_num) (by norm_num)
        (by norm_num)).mono_left nhdsWithin_le_nhds
    have h2 := indicator_Ico_tendsto_right_right (a := (1 / 2 : ℝ)) (b := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num)
    simpa [f₀, x₀] using h1.sub h2
  have hA0 : breakJump f₀ x₀ 0 = -1 := by rw [breakJump_def, jumpAt_eq_of_tendsto hL0 hR0]; norm_num
  have hA1 : breakJump f₀ x₀ 1 = 2 := by rw [breakJump_def, jumpAt_eq_of_tendsto hL1 hR1]; norm_num
  have hA2 : breakJump f₀ x₀ 2 = -1 := by rw [breakJump_def, jumpAt_eq_of_tendsto hL2 hR2]; norm_num
  have hf₀_hd : ∀ t ∈ Set.Ico (0 : ℝ) 1, (∀ i : Fin 3, t ≠ (x₀ i : ℝ)) → HasDerivAt f₀ 0 t :=
    fun t ht hne ↦ by
      have hd1 := indicator_Ico_hasDerivAt_of_ne (a := (1 / 4 : ℝ)) (b := 1 / 2) (by norm_num)
        (by norm_num) (by norm_num) ht (by simpa [x₀] using hne 0) (by simpa [x₀] using hne 1)
      have hd2 := indicator_Ico_hasDerivAt_of_ne (a := (1 / 2 : ℝ)) (b := 3 / 4) (by norm_num)
        (by norm_num) (by norm_num) ht (by simpa [x₀] using hne 1) (by simpa [x₀] using hne 2)
      have hsub := hd1.sub hd2
      rw [sub_self] at hsub
      exact hsub
  have hdecomp₀ : HasRatBreakDecomp f₀ x₀ (fun _ ↦ 0) :=
    ⟨hf₀_per, by omega, hx₀_mono, hx₀_mem, fun t ht hne ↦ (hf₀_hd t ht hne).differentiableAt,
      boundedVariationOn_zero_fun _, fun t ht hne ↦ (hf₀_hd t ht hne).deriv, 0, 0, 1, hL0, hR0,
      by norm_num⟩
  have htot₀ : totalBreakJump f₀ x₀ = 0 := by
    rw [totalBreakJump_def, Fin.sum_univ_three, hA0, hA1, hA2]; norm_num
  have htail₀ : tailJumpMoment f₀ x₀ = 0 := by
    rw [tailJumpMoment_eq_sum_breakJump_mul, Fin.sum_univ_three, hA0, hA1, hA2]
    simp [x₀]; norm_num
  let f : ℝ → ℝ := fun t ↦ f₀ (t + ((3 / 8 : ℚ) : ℝ))
  let x : Fin 3 → ℚ := shiftedRatBreaks x₀ (3 / 8)
  have hdecomp : HasRatBreakDecomp f x (fun _ ↦ 0) := hdecomp₀.translate_rat (3 / 8)
  have htail_f : tailJumpMoment f x = -1 := by
    have htr := tailJumpMoment_translate_rat hf₀_per hx₀_mem (y := (3 / 8 : ℚ))
      (by norm_num) (by norm_num)
    rw [htail₀, htot₀, mul_zero, sub_zero, zero_add, Fin.sum_univ_three, hA0, hA1, hA2] at htr
    change tailJumpMoment f x = _ at htr
    rw [htr]
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hf_shift_back : (fun t ↦ f (t + ((5 / 8 : ℚ) : ℝ))) = f₀ := by
    ext t; dsimp only [f]
    rw [show t + ((5 / 8 : ℚ) : ℝ) + ((3 / 8 : ℚ) : ℝ) = t + 1 by push_cast; ring]
    exact hf₀_per t
  have hx_shift_back : shiftedRatBreaks x (5 / 8) = x₀ := by
    refine shiftedRatBreaks_eq_of_image_eq (hdecomp.translate_rat (5 / 8)).2.2.1 hx₀_mono ?_
    have hfr_id : ∀ i : Fin 3, Int.fract (Int.fract (x₀ i - (3 / 8 : ℚ)) - (5 / 8 : ℚ)) =
        x₀ i := fun i ↦ by
      fin_cases i
      · change Int.fract (Int.fract ((1 / 4 : ℚ) - 3 / 8) - 5 / 8) = 1 / 4
        rw [fract_rat_eq_sub_int (1 / 4 - 3 / 8) (-1) (by norm_num) (by norm_num),
          fract_rat_eq_sub_int _ 0 (by norm_num) (by norm_num)]; norm_num
      · change Int.fract (Int.fract ((1 / 2 : ℚ) - 3 / 8) - 5 / 8) = 1 / 2
        rw [fract_rat_eq_sub_int (1 / 2 - 3 / 8) 0 (by norm_num) (by norm_num),
          fract_rat_eq_sub_int _ (-1) (by norm_num) (by norm_num)]; norm_num
      · change Int.fract (Int.fract ((3 / 4 : ℚ) - 3 / 8) - 5 / 8) = 3 / 4
        rw [fract_rat_eq_sub_int (3 / 4 - 3 / 8) 0 (by norm_num) (by norm_num),
          fract_rat_eq_sub_int _ (-1) (by norm_num) (by norm_num)]; norm_num
    let σ₁ := Tuple.sort fun i : Fin 3 ↦ Int.fract (x₀ i - (3 / 8 : ℚ))
    let σ₂ := Tuple.sort fun i : Fin 3 ↦ Int.fract (x i - (5 / 8 : ℚ))
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨σ₁ (σ₂ j), ?_⟩
      rw [show shiftedRatBreaks x (5 / 8) j = Int.fract (x (σ₂ j) - (5 / 8 : ℚ)) from rfl,
        show x (σ₂ j) = Int.fract (x₀ (σ₁ (σ₂ j)) - (3 / 8 : ℚ)) from rfl]
      exact (hfr_id (σ₁ (σ₂ j))).symm
    · rintro ⟨i, rfl⟩
      refine ⟨σ₂.symm (σ₁.symm i), ?_⟩
      rw [show shiftedRatBreaks x (5 / 8) (σ₂.symm (σ₁.symm i)) =
          Int.fract (x (σ₂ (σ₂.symm (σ₁.symm i))) - (5 / 8 : ℚ)) from rfl,
        Equiv.apply_symm_apply,
        show x (σ₁.symm i) = Int.fract (x₀ (σ₁ (σ₁.symm i)) - (3 / 8 : ℚ)) from rfl,
        Equiv.apply_symm_apply]
      exact hfr_id i
  refine ⟨f, 3, x, fun _ ↦ 0, 5 / 8, hdecomp, by norm_num, by norm_num,
    Or.inr (by rw [htail_f]; norm_num), ?_, ?_⟩
  · rw [hf_shift_back, hx_shift_back]; exact htot₀
  · rw [hf_shift_back, hx_shift_back]; exact htail₀

end ErrataCounterexamples

end Papers.arxiv_2303_15992
