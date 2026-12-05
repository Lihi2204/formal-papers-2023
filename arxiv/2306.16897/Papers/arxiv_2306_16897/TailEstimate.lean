module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "On the exact survival
   probability by setting discrete random variables in E. Sparre Andersen's model",
   arXiv:2306.16897, https://arxiv.org/abs/2306.16897, DOI:
   https://doi.org/10.3934/puqr.2023020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16897.Model

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2306_16897.LawInvariance
import Papers.arxiv_2306_16897.SurvivalRecurrence
import TauCeti.Probability.Independence.InfinitePi

/-!
# Repaired Tail Estimate and Counterexample

Repaired lower and upper tail bounds on `intSurvProb P X Y 0 - ∑ i ∈ Icc 1 m, ...` together with
a canonical `Measure.infinitePi` counterexample refuting the printed reversed bound.

## Main declarations

- `sInf_intSurvProb_Ici`, `ineq_est_repaired`, `ineq_est_repaired_sInf`: repaired tail bounds.
- `ineq_est_counterexample`: disproof of the printed `≥ -m - 1` lower bound.

## Source correspondence

All references are to `sn-article.tex`:
- Estimate `\eqref{ineq:est}` (lines 178–182): `sInf_intSurvProb_Ici`, `ineq_est_repaired`,
  `ineq_est_repaired_sInf`, `ineq_est_counterexample`.

## Formalization Notes

1. In `\eqref{ineq:est}` (`sn-article.tex`, line 180), the lower and upper bounds use
   `\mathbb{P}(X - c\theta \geqslant -m - 1)` instead of
   `\mathbb{P}(X - c\theta \leqslant -m - 1)`. Repaired in `ineq_est_repaired` and
   `ineq_est_repaired_sInf`, and refuted as printed in `ineq_est_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16897

open Filter MeasureTheory Topology ProbabilityTheory
open scoped ENNReal MeasureTheory


/-! ### 2. Repaired tail estimate and counterexample -/

section TailEstimate

variable {Ω : Type*} [MeasurableSpace Ω]

/-- By monotonicity of `intSurvProb`, the infimum over `[m + 1, ∞)` is attained at `m + 1`. -/
theorem sInf_intSurvProb_Ici (P : Measure Ω) [IsFiniteMeasure P] (X Y : ℕ → Ω → ℕ) (m : ℕ) :
    sInf ((fun i ↦ intSurvProb P X Y i) '' Set.Ici (m + 1)) = intSurvProb P X Y (m + 1) := by
  refine le_antisymm ?_ ?_
  · exact csInf_le
      ⟨intSurvProb P X Y (m + 1), by rintro y ⟨i, hi, rfl⟩; exact intSurvProb_mono P X Y hi⟩
      ⟨m + 1, Set.mem_Ici.2 le_rfl, rfl⟩
  · exact le_csInf ⟨intSurvProb P X Y (m + 1), ⟨m + 1, Set.mem_Ici.2 le_rfl, rfl⟩⟩
      (by rintro y ⟨i, hi, rfl⟩; exact intSurvProb_mono P X Y hi)

/-- Tail-event lower and upper bounds on `intSurvProb P X Y 0 - ∑ i ∈ Icc 1 m, ...` using
`stepCdf P (X 0) (Y 0) (-m - 1)` (the event `X 0 - Y 0 ≤ -m - 1`) and `intSurvProb P X Y (m + 1)`.
-/
theorem ineq_est_repaired (P : Measure Ω) {X Y : ℕ → Ω → ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (m : ℕ) :
    intSurvProb P X Y (m + 1) * stepCdf P (X 0) (Y 0) (-(m : ℤ) - 1) ≤
        intSurvProb P X Y 0 -
          ∑ i ∈ Finset.Icc 1 m, intSurvProb P X Y i * stepPmf P (X 0) (Y 0) (-(i : ℤ)) ∧
      intSurvProb P X Y 0 -
          ∑ i ∈ Finset.Icc 1 m, intSurvProb P X Y i * stepPmf P (X 0) (Y 0) (-(i : ℤ)) ≤
        stepCdf P (X 0) (Y 0) (-(m : ℤ) - 1) := by
  have := hX.isProbabilityMeasure
  let g : ℕ → ℝ := fun r ↦ intSurvProb P X Y (r + 1) * stepPmf P (X 0) (Y 0) (-(r + 1 : ℤ))
  have hg_sum : Summable g := by
    have h := summable_intSurvProb_mul_stepPmf P hX hY hXY hidX hidY 0
    simpa [g, neg_add] using h
  have hzero : intSurvProb P X Y 0 = ∑' r : ℕ, g r :=
    intSurvProb_zero_eq_tsum P hX hY hXY hidX hidY
  have hsplit := hg_sum.sum_add_tsum_nat_add m
  have hfin_eq : ∑ r ∈ Finset.range m, g r =
      ∑ i ∈ Finset.Icc 1 m, intSurvProb P X Y i * stepPmf P (X 0) (Y 0) (-(i : ℤ)) :=
    Finset.sum_bij (fun r _ ↦ r + 1)
      (fun r hr ↦ Finset.mem_Icc.2 ⟨Nat.le_add_left 1 r, by rw [Finset.mem_range] at hr; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - 1, Finset.mem_range.2 (by rw [Finset.mem_Icc] at hi; omega),
        by rw [Finset.mem_Icc] at hi; omega⟩)
      (fun r _ ↦ by simp [g])
  have hdiff : intSurvProb P X Y 0 -
      ∑ i ∈ Finset.Icc 1 m, intSurvProb P X Y i * stepPmf P (X 0) (Y 0) (-(i : ℤ)) =
      ∑' k : ℕ, g (k + m) := by linarith
  have htail_sum : Summable fun k : ℕ ↦ g (k + m) := (summable_nat_add_iff m).2 hg_sum
  have hpmf_sum : Summable fun k : ℕ ↦ stepPmf P (X 0) (Y 0) (-(m : ℤ) - 1 - (k : ℤ)) :=
    (summable_stepPmf (hidX 0).aemeasurable_fst (hidY 0).aemeasurable_fst).comp_injective
      (fun a b h ↦ by omega)
  have hcdf : stepCdf P (X 0) (Y 0) (-(m : ℤ) - 1) =
      ∑' k : ℕ, stepPmf P (X 0) (Y 0) (-(m : ℤ) - 1 - (k : ℤ)) :=
    stepCdf_eq_tsum_stepPmf (hidX 0).aemeasurable_fst (hidY 0).aemeasurable_fst _
  have hgk_eq (k : ℕ) : g (k + m) =
      intSurvProb P X Y (m + 1 + k) * stepPmf P (X 0) (Y 0) (-(m : ℤ) - 1 - (k : ℤ)) := by
    simp only [g]
    rw [show k + m + 1 = m + 1 + k by omega,
      show -(↑(k + m) + 1 : ℤ) = -(m : ℤ) - 1 - (k : ℤ) by omega]
  rw [hdiff, hcdf]
  refine ⟨?_, ?_⟩
  · rw [← tsum_mul_left]
    refine (hpmf_sum.mul_left _).tsum_le_tsum (fun k ↦ ?_) htail_sum
    rw [hgk_eq k]
    exact mul_le_mul_of_nonneg_right (intSurvProb_mono P X Y (Nat.le_add_right _ _))
      (stepPmf_nonneg _ _ _ _)
  · refine htail_sum.tsum_le_tsum (fun k ↦ ?_) hpmf_sum
    rw [hgk_eq k]
    calc intSurvProb P X Y (m + 1 + k) * stepPmf P (X 0) (Y 0) (-(m : ℤ) - 1 - (k : ℤ))
        ≤ 1 * stepPmf P (X 0) (Y 0) (-(m : ℤ) - 1 - (k : ℤ)) :=
          mul_le_mul_of_nonneg_right (intSurvProb_le_one P X Y _) (stepPmf_nonneg _ _ _ _)
      _ = stepPmf P (X 0) (Y 0) (-(m : ℤ) - 1 - (k : ℤ)) := one_mul _

/-- Infimum formulation of the tail-event lower and upper bounds on
`intSurvProb P X Y 0 - ∑ i ∈ Icc 1 m, ...` using
`sInf ((fun i ↦ intSurvProb P X Y i) '' Set.Ici (m + 1))`. -/
theorem ineq_est_repaired_sInf (P : Measure Ω) {X Y : ℕ → Ω → ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (m : ℕ) :
    sInf ((fun i ↦ intSurvProb P X Y i) '' Set.Ici (m + 1)) *
          stepCdf P (X 0) (Y 0) (-(m : ℤ) - 1) ≤
        intSurvProb P X Y 0 -
          ∑ i ∈ Finset.Icc 1 m, intSurvProb P X Y i * stepPmf P (X 0) (Y 0) (-(i : ℤ)) ∧
      intSurvProb P X Y 0 -
          ∑ i ∈ Finset.Icc 1 m, intSurvProb P X Y i * stepPmf P (X 0) (Y 0) (-(i : ℤ)) ≤
        stepCdf P (X 0) (Y 0) (-(m : ℤ) - 1) := by
  have := hX.isProbabilityMeasure
  rw [sInf_intSurvProb_Ici P X Y m]
  exact ineq_est_repaired P hX hY hXY hidX hidY m

/-! #### Counterexample to the printed `≥ -m - 1` bound for the residual tail estimate -/

private lemma threeQuarters_add_oneQuarter : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
  rw [← ENNReal.add_div]; norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma lintegral_w_eq_one (k : ℕ) :
    let μp := twoPointNatPmf 0 2 (by omega) (3 / 4) (1 / 4) threeQuarters_add_oneQuarter
    let P := Measure.infinitePi fun _ : ℕ ↦ μp.toMeasure
    let w : ℕ → ℝ≥0∞ := fun x ↦ if x = 0 then (1 / 3 : ℝ≥0∞) else if x = 2 then 3 else 1
    ∫⁻ ω, w (ω k) ∂P = 1 := by
  intro μp P w
  have hm : Measurable w := measurable_of_countable _
  rw [← lintegral_map hm (measurable_pi_apply k), Measure.infinitePi_map_eval,
    twoPointNatPmf_toMeasure (by omega) threeQuarters_add_oneQuarter,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hm, lintegral_dirac' _ hm]
  simp only [w, ↓reduceIte, OfNat.ofNat_ne_zero, smul_eq_mul]
  rw [show (3 / 4 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) = 1 / 4 by
      simp only [div_eq_mul_inv, one_mul]
      rw [mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul],
    show (1 / 4 : ℝ≥0∞) * 3 = 3 / 4 by simp only [div_eq_mul_inv]; ring]
  rw [add_comm]
  exact threeQuarters_add_oneQuarter

private lemma prod_w_ge_nine_of_support {k : ℕ} {ω : ℕ → ℕ}
    (hsupp : ∀ i ∈ Finset.range (k + 1), ω i = 0 ∨ ω i = 2)
    (hsum : 2 ≤ ∑ i ∈ Finset.range (k + 1), ((ω i : ℤ) - 1)) :
    (9 : ℝ≥0∞) ≤ ∏ i ∈ Finset.range (k + 1),
      (if ω i = 0 then (1 / 3 : ℝ≥0∞) else if ω i = 2 then 3 else 1) := by
  let A2 := (Finset.range (k + 1)).filter fun i ↦ ω i = 2
  let A0 := (Finset.range (k + 1)).filter fun i ↦ ω i = 0
  have hpart : Disjoint A2 A0 ∧ A2 ∪ A0 = Finset.range (k + 1) := by
    refine ⟨Finset.disjoint_filter.2 fun i _ h1 h2 ↦ by omega, ?_⟩
    ext i; simp only [A2, A0, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1, fun h ↦ ?_⟩
    rcases hsupp i (Finset.mem_range.2 h) with h0 | h2
    · exact Or.inr ⟨h, h0⟩
    · exact Or.inl ⟨h, h2⟩
  have hS : ∑ i ∈ Finset.range (k + 1), ((ω i : ℤ) - 1) = (A2.card : ℤ) - (A0.card : ℤ) := by
    rw [← hpart.2, Finset.sum_union hpart.1]
    have h2 : ∑ i ∈ A2, ((ω i : ℤ) - 1) = (A2.card : ℤ) := by
      calc ∑ i ∈ A2, ((ω i : ℤ) - 1) = ∑ _i ∈ A2, (1 : ℤ) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]; norm_num
        _ = (A2.card : ℤ) := by simp
    have h0 : ∑ i ∈ A0, ((ω i : ℤ) - 1) = -(A0.card : ℤ) := by
      calc ∑ i ∈ A0, ((ω i : ℤ) - 1) = ∑ _i ∈ A0, (-1 : ℤ) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]; norm_num
        _ = -(A0.card : ℤ) := by simp
    rw [h2, h0]; ring
  have hcard : A0.card + 2 ≤ A2.card := by omega
  have hprod : ∏ i ∈ Finset.range (k + 1),
      (if ω i = 0 then (1 / 3 : ℝ≥0∞) else if ω i = 2 then 3 else 1) =
      (3 : ℝ≥0∞) ^ A2.card * (3⁻¹ : ℝ≥0∞) ^ A0.card := by
    rw [← hpart.2, Finset.prod_union hpart.1]
    have hp2 : ∏ i ∈ A2, (if ω i = 0 then (1 / 3 : ℝ≥0∞) else if ω i = 2 then 3 else 1) =
        (3 : ℝ≥0∞) ^ A2.card := by
      calc _ = ∏ _i ∈ A2, (3 : ℝ≥0∞) :=
            Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.1 hi).2]
        _ = (3 : ℝ≥0∞) ^ A2.card := by simp
    have hp0 : ∏ i ∈ A0, (if ω i = 0 then (1 / 3 : ℝ≥0∞) else if ω i = 2 then 3 else 1) =
        (3⁻¹ : ℝ≥0∞) ^ A0.card := by
      calc _ = ∏ _i ∈ A0, (3⁻¹ : ℝ≥0∞) :=
            Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.1 hi).2, one_div]
        _ = (3⁻¹ : ℝ≥0∞) ^ A0.card := by simp
    rw [hp2, hp0]
  rw [hprod, show A2.card = (A2.card - A0.card) + A0.card by omega, pow_add, mul_assoc,
    ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, mul_one]
  calc (9 : ℝ≥0∞) = (3 : ℝ≥0∞) ^ 2 := by norm_num
    _ ≤ (3 : ℝ≥0∞) ^ (A2.card - A0.card) :=
        pow_le_pow_right₀ (by norm_num) (by omega)

private lemma counterexample_ek_bound (T k : ℕ) (hk : k < T) :
    let μp := twoPointNatPmf 0 2 (by omega) (3 / 4) (1 / 4) threeQuarters_add_oneQuarter
    let P := Measure.infinitePi fun _ : ℕ ↦ μp.toMeasure
    let w : ℕ → ℝ≥0∞ := fun x ↦ if x = 0 then (1 / 3 : ℝ≥0∞) else if x = 2 then 3 else 1
    let S : ℕ → (ℕ → ℕ) → ℤ := fun n ω ↦ ∑ i ∈ Finset.range n, ((ω i : ℤ) - 1)
    let E : ℕ → Set (ℕ → ℕ) := fun k ↦
      {ω | (∀ j ∈ Finset.Icc 1 k, S j ω < 2) ∧ 2 ≤ S (k + 1) ω}
    9 * P (E k) ≤ ∫⁻ ω in E k, ∏ i ∈ Finset.range T, w (ω i) ∂P := by
  classical
  intro μp P w S E
  have hmw : Measurable w := measurable_of_countable _
  have hmS (n : ℕ) : Measurable (S n) :=
    Finset.measurable_sum _ fun i _ ↦
      ((measurable_of_countable (fun a : ℕ ↦ (a : ℤ))).comp (measurable_pi_apply i)).sub
        measurable_const
  have hmE : MeasurableSet (E k) := by
    have heq : E k = (⋂ j ∈ Finset.Icc 1 k, {ω : ℕ → ℕ | S j ω < 2}) ∩
        {ω : ℕ → ℕ | 2 ≤ S (k + 1) ω} := by ext; simp [E]
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun j _ ↦ (hmS j) measurableSet_Iio).inter
      ((hmS (k + 1)) measurableSet_Ici)
  have hind_eval : iIndepFun (fun i (ω : ℕ → ℕ) ↦ ω i) P :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hsupp (i : ℕ) : ∀ᵐ ω ∂P, ω i = 0 ∨ ω i = 2 :=
    ae_mem_twoPoint_infinitePi (by omega) threeQuarters_add_oneQuarter i
  have hdisj_idx : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) T) :=
    Finset.disjoint_left.2 fun i hi1 hi2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
  have hind_blk := hind_eval.indepFun_finset (Finset.range (k + 1)) (Finset.Ico (k + 1) T)
    hdisj_idx (fun i ↦ measurable_pi_apply i)
  let H (g : Finset.range (k + 1) → ℕ) (j : ℕ) : ℤ :=
    ∑ i ∈ Finset.univ.filter (fun i : Finset.range (k + 1) ↦ i.1 < j), ((g i : ℤ) - 1)
  let S_head : Set (Finset.range (k + 1) → ℕ) :=
    {g | (∀ j ∈ Finset.Icc 1 k, H g j < 2) ∧ 2 ≤ H g (k + 1)}
  let F_head (g : Finset.range (k + 1) → ℕ) : ℝ≥0∞ :=
    S_head.indicator (fun g ↦ ∏ i : Finset.range (k + 1), w (g i)) g
  let F_tail (g : Finset.Ico (k + 1) T → ℕ) : ℝ≥0∞ :=
    ∏ i : Finset.Ico (k + 1) T, w (g i)
  have hm_H (j : ℕ) : Measurable fun g : Finset.range (k + 1) → ℕ ↦ H g j :=
    Finset.measurable_sum _ fun i _ ↦
      ((measurable_of_countable (fun a : ℕ ↦ (a : ℤ))).comp (measurable_pi_apply i)).sub
        measurable_const
  have hm_head_set : MeasurableSet S_head := by
    have heq : S_head =
        (⋂ j ∈ Finset.Icc 1 k, {g : Finset.range (k + 1) → ℕ | H g j < 2}) ∩
          {g : Finset.range (k + 1) → ℕ | 2 ≤ H g (k + 1)} := by ext; simp [S_head]
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun j _ ↦ (hm_H j) measurableSet_Iio).inter
      ((hm_H (k + 1)) measurableSet_Ici)
  have hm_head : Measurable F_head :=
    (Finset.measurable_prod _ fun i _ ↦ hmw.comp (measurable_pi_apply i)).indicator hm_head_set
  have hm_tail : Measurable F_tail :=
    Finset.measurable_prod _ fun i _ ↦ hmw.comp (measurable_pi_apply i)
  have hH_eq (ω : ℕ → ℕ) {j : ℕ} (hj : j ≤ k + 1) :
      H (fun i : Finset.range (k + 1) ↦ ω i) j = S j ω := by
    dsimp [H, S]
    exact Finset.sum_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ by
        rw [Finset.mem_range] at hi
        exact ⟨⟨i, Finset.mem_range.2 (by omega)⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hhead_eq (ω : ℕ → ℕ) :
      F_head (fun i : Finset.range (k + 1) ↦ ω i) =
        (E k).indicator (fun ω ↦ ∏ i ∈ Finset.range (k + 1), w (ω i)) ω := by
    have hmem : (fun i : Finset.range (k + 1) ↦ ω i) ∈ S_head ↔ ω ∈ E k := by
      simp only [S_head, E, Set.mem_ofPred_eq]
      refine and_congr (forall₂_congr fun j hj ↦ ?_) ?_
      · rw [hH_eq ω (by rw [Finset.mem_Icc] at hj; omega)]
      · rw [hH_eq ω le_rfl]
    have hprod_eq : ∏ i : Finset.range (k + 1), w (ω i.1) =
        ∏ i ∈ Finset.range (k + 1), w (ω i) :=
      Finset.prod_coe_sort (Finset.range (k + 1)) (fun i ↦ w (ω i))
    dsimp only [F_head]
    by_cases hω : ω ∈ E k
    · rw [Set.indicator_of_mem (hmem.2 hω), Set.indicator_of_mem hω, hprod_eq]
    · rw [Set.indicator_of_notMem (mt hmem.1 hω), Set.indicator_of_notMem hω]
  have htail_eq (ω : ℕ → ℕ) :
      F_tail (fun i : Finset.Ico (k + 1) T ↦ ω i) = ∏ i ∈ Finset.Ico (k + 1) T, w (ω i) :=
    Finset.prod_coe_sort (Finset.Ico (k + 1) T) (fun i ↦ w (ω i))
  have hprod_split (ω : ℕ → ℕ) :
      (∏ i ∈ Finset.range (k + 1), w (ω i)) * (∏ i ∈ Finset.Ico (k + 1) T, w (ω i)) =
        ∏ i ∈ Finset.range T, w (ω i) := by
    rw [← Finset.prod_union hdisj_idx, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico
      (Nat.zero_le _) (by omega), ← Finset.range_eq_Ico]
  have hsplit_int :
      ∫⁻ ω in E k, ∏ i ∈ Finset.range T, w (ω i) ∂P =
        (∫⁻ ω in E k, ∏ i ∈ Finset.range (k + 1), w (ω i) ∂P) *
          ∫⁻ ω, ∏ i ∈ Finset.Ico (k + 1) T, w (ω i) ∂P := by
    rw [← lintegral_indicator hmE, ← lintegral_indicator hmE]
    have hmul_fn : (fun ω ↦ (E k).indicator (fun ω ↦ ∏ i ∈ Finset.range T, w (ω i)) ω) =
        fun ω ↦ F_head (fun i : Finset.range (k + 1) ↦ ω i) *
          F_tail (fun i : Finset.Ico (k + 1) T ↦ ω i) := by
      ext ω
      rw [hhead_eq ω, htail_eq ω]
      by_cases hω : ω ∈ E k
      · simp [hω, hprod_split ω]
      · simp [hω]
    rw [hmul_fn]
    have hind_comp := hind_blk.comp hm_head hm_tail
    have h1 := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (hm_head.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1))
      (hm_tail.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1))
      hind_comp
    simp only [Function.comp_apply, hhead_eq, htail_eq] at h1
    exact h1
  have htail_one : ∫⁻ ω, ∏ i ∈ Finset.Ico (k + 1) T, w (ω i) ∂P = 1 := by
    have hind_w : iIndepFun (fun i (ω : ℕ → ℕ) ↦ w (ω i)) P :=
      hind_eval.comp (fun _ ↦ w) (fun _ ↦ hmw)
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind_w
      (fun i ↦ hmw.comp (measurable_pi_apply i))]
    exact Finset.prod_eq_one fun i _ ↦ lintegral_w_eq_one i
  have hlower : 9 * P (E k) ≤ ∫⁻ ω in E k, ∏ i ∈ Finset.range (k + 1), w (ω i) ∂P := by
    have hae_le : ∀ᵐ ω ∂P.restrict (E k), 9 ≤ ∏ i ∈ Finset.range (k + 1), w (ω i) := by
      rw [ae_restrict_iff' hmE]
      have hae_supp : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (k + 1), ω i = 0 ∨ ω i = 2 :=
        ae_all_iff.2 hsupp |>.mono fun _ h i _ ↦ h i
      filter_upwards [hae_supp] with ω hω hEk
      exact prod_w_ge_nine_of_support hω hEk.2
    calc 9 * P (E k) = ∫⁻ _ in E k, (9 : ℝ≥0∞) ∂P := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ω in E k, ∏ i ∈ Finset.range (k + 1), w (ω i) ∂P := lintegral_mono_ae hae_le
  rw [hsplit_int, htail_one, mul_one]
  exact hlower

private lemma counterexample_surv2_lower :
    let μp := twoPointNatPmf 0 2 (by omega) (3 / 4) (1 / 4) threeQuarters_add_oneQuarter
    let P := Measure.infinitePi fun _ : ℕ ↦ μp.toMeasure
    8 / 9 ≤ intSurvProb P (fun n ω ↦ ω n) (fun _ _ ↦ 1) 2 := by
  intro μp P
  let X : ℕ → (ℕ → ℕ) → ℕ := fun n ω ↦ ω n
  let Y : ℕ → (ℕ → ℕ) → ℕ := fun _ _ ↦ 1
  let w : ℕ → ℝ≥0∞ := fun x ↦ if x = 0 then (1 / 3 : ℝ≥0∞) else if x = 2 then 3 else 1
  have hmw : Measurable w := measurable_of_countable _
  have hind_eval : iIndepFun (fun i (ω : ℕ → ℕ) ↦ ω i) P :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  let S : ℕ → (ℕ → ℕ) → ℤ := fun n ω ↦ ∑ i ∈ Finset.range n, ((ω i : ℤ) - 1)
  have hfin_bound (T : ℕ) : 8 / 9 ≤ intFinSurvProb P X Y 2 T := by
    classical
    let E : ℕ → Set (ℕ → ℕ) := fun k ↦
      {ω | (∀ j ∈ Finset.Icc 1 k, S j ω < 2) ∧ 2 ≤ S (k + 1) ω}
    have hmS (n : ℕ) : Measurable (S n) :=
      Finset.measurable_sum _ fun i _ ↦
        ((measurable_of_countable (fun a : ℕ ↦ (a : ℤ))).comp (measurable_pi_apply i)).sub
          measurable_const
    have hmE (k : ℕ) : MeasurableSet (E k) := by
      have heq : E k = (⋂ j ∈ Finset.Icc 1 k, {ω : ℕ → ℕ | S j ω < 2}) ∩
          {ω : ℕ → ℕ | 2 ≤ S (k + 1) ω} := by ext; simp [E]
      rw [heq]
      exact (Finset.measurableSet_biInter _ fun j _ ↦ (hmS j) measurableSet_Iio).inter
        ((hmS (k + 1)) measurableSet_Ici)
    have hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (E k₁) (E k₂) := fun k₁ k₂ hne ↦ by
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact Set.disjoint_left.2 fun ω h1 h2 ↦ by
          have ha := h1.2
          have hb := h2.1 (k₁ + 1) (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 k₁, hlt⟩)
          omega
      · exact False.elim (hne rfl)
      · exact Set.disjoint_right.2 fun ω h2 h1 ↦ by
          have ha := h2.2
          have hb := h1.1 (k₂ + 1) (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 k₂, hgt⟩)
          omega
    have htot_one : ∫⁻ ω, ∏ i ∈ Finset.range T, w (ω i) ∂P = 1 := by
      have hind_w : iIndepFun (fun i (ω : ℕ → ℕ) ↦ w (ω i)) P :=
        hind_eval.comp (fun _ ↦ w) (fun _ ↦ hmw)
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind_w
        (fun i ↦ hmw.comp (measurable_pi_apply i))]
      exact Finset.prod_eq_one fun i _ ↦ lintegral_w_eq_one i
    have hU_le : 9 * P (⋃ k ∈ Finset.range T, E k) ≤ 1 := by
      calc 9 * P (⋃ k ∈ Finset.range T, E k)
          = 9 * ∑ k ∈ Finset.range T, P (E k) := by
            rw [measure_biUnion_finset (fun k₁ _ k₂ _ h ↦ hdisj h) (fun k _ ↦ hmE k)]
        _ = ∑ k ∈ Finset.range T, 9 * P (E k) := Finset.mul_sum _ _ _
        _ ≤ ∑ k ∈ Finset.range T, ∫⁻ ω in E k, ∏ i ∈ Finset.range T, w (ω i) ∂P :=
            Finset.sum_le_sum fun k hk ↦ counterexample_ek_bound T k (Finset.mem_range.1 hk)
        _ = ∫⁻ ω in ⋃ k ∈ Finset.range T, E k, ∏ i ∈ Finset.range T, w (ω i) ∂P := by
            rw [← lintegral_biUnion_finset (fun k₁ _ k₂ _ h ↦ hdisj h) (fun k _ ↦ hmE k)]
        _ ≤ ∫⁻ ω, ∏ i ∈ Finset.range T, w (ω i) ∂P := setLIntegral_le_lintegral _ _
        _ = 1 := htot_one
    have hruin_sub :
        {ω | ∀ n ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range n, ((X i ω : ℤ) - (Y i ω : ℤ)) < 2}ᶜ ⊆
          ⋃ k ∈ Finset.range T, E k := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt, Finset.mem_Icc] at hω
      let bad := (Finset.Icc 1 T).filter fun n ↦ 2 ≤ S n ω
      have hbad : bad.Nonempty := by
        obtain ⟨n, hn, hge⟩ := hω
        exact ⟨n, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 hn, hge⟩⟩
      let n₀ := bad.min' hbad
      have hn₀_mem := Finset.min'_mem bad hbad
      rw [Finset.mem_filter, Finset.mem_Icc] at hn₀_mem
      refine Set.mem_biUnion (Finset.mem_range.2 (by omega : n₀ - 1 < T)) ⟨fun j hj ↦ ?_, ?_⟩
      · rw [Finset.mem_Icc] at hj
        by_contra hge
        push Not at hge
        have hmem : j ∈ bad := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj.1, by omega⟩, hge⟩
        have hle := Finset.min'_le bad j hmem
        omega
      · rw [Nat.sub_add_cancel hn₀_mem.1.1]; exact hn₀_mem.2
    have hruin_le :
        P {ω | ∀ n ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range n, ((X i ω : ℤ) - (Y i ω : ℤ)) < 2}ᶜ ≤
          1 / 9 := by
      have hle : 9 * P {ω | ∀ n ∈ Finset.Icc 1 T,
          ∑ i ∈ Finset.range n, ((X i ω : ℤ) - (Y i ω : ℤ)) < 2}ᶜ ≤ 1 :=
        (mul_le_mul_right (measure_mono hruin_sub) 9).trans hU_le
      calc P _ ≤ 9⁻¹ * (9 * P _) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
        _ ≤ 9⁻¹ * 1 := mul_le_mul_right hle _
        _ = 1 / 9 := by simp [one_div]
    have hm_surv :
        MeasurableSet
          {ω | ∀ n ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range n, ((X i ω : ℤ) - (Y i ω : ℤ)) < 2} := by
      have heq :
          {ω | ∀ n ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range n, ((X i ω : ℤ) - (Y i ω : ℤ)) < 2} =
            ⋂ n ∈ Finset.Icc 1 T,
              {ω : ℕ → ℕ | ∑ i ∈ Finset.range n, ((X i ω : ℤ) - (Y i ω : ℤ)) < 2} := by
        ext; simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun n _ ↦ (hmS n) measurableSet_Iio
    have hprob_eq :
        P {ω | ∀ n ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range n, ((X i ω : ℤ) - (Y i ω : ℤ)) < 2} =
          1 - P {ω | ∀ n ∈ Finset.Icc 1 T,
            ∑ i ∈ Finset.range n, ((X i ω : ℤ) - (Y i ω : ℤ)) < 2}ᶜ := by
      simpa using prob_compl_eq_one_sub hm_surv.compl
    have hsurv_ennreal : (8 / 9 : ℝ≥0∞) ≤
        P {ω | ∀ n ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range n, ((X i ω : ℤ) - (Y i ω : ℤ)) < 2} := by
      rw [hprob_eq]
      have h89 : (8 / 9 : ℝ≥0∞) + 1 / 9 = 1 := by
        rw [← ENNReal.add_div]; norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)
      refine ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) ?_
      calc (8 / 9 : ℝ≥0∞) + P _ᶜ ≤ (8 / 9 : ℝ≥0∞) + 1 / 9 := add_le_add_right hruin_le _
        _ = 1 := h89
    rw [intFinSurvProb_def, measureReal_def]
    have htoReal := ENNReal.toReal_mono (measure_ne_top P _) hsurv_ennreal
    simpa [ENNReal.toReal_div] using htoReal
  have hmX (n : ℕ) : AEMeasurable (X n) P := (measurable_pi_apply n).aemeasurable
  have hmY (n : ℕ) : AEMeasurable (Y n) P := measurable_const.aemeasurable
  exact ge_of_tendsto (tendsto_intFinSurvProb_atTop P hmX hmY 2) (Eventually.of_forall hfin_bound)

/-- Counterexample refuting the reversed non-negative-tail bound
`sInf (intSurvProb '' Ici 2) * P(X 0 - Y 0 ≥ -1 - 1) ≤ intSurvProb 0 - intSurvProb 1 * stepPmf (-1)`
on a canonical `Measure.infinitePi` probability space satisfying all standing model assumptions
(`X ∈ {0, 2}` with weights `3/4, 1/4`, `Y ≡ 1`, `m = 1`, net profit `1/2 > 0`). -/
theorem ineq_est_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : ℕ → Ω → ℕ),
      iIndepFun X P ∧ iIndepFun Y P ∧ IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P ∧
      (∀ n, IdentDistrib (X n) (X 0) P P) ∧ (∀ n, IdentDistrib (Y n) (Y 0) P P) ∧
      (∀ ω, Y 0 ω = 1) ∧ 0 < P.real {ω | X 0 ω = 0} ∧
      0 < ∫ ω, (Y 0 ω : ℝ) - (X 0 ω : ℝ) ∂P ∧
      intSurvProb P X Y 0 - intSurvProb P X Y 1 * stepPmf P (X 0) (Y 0) (-1) = 0 ∧
      P.real {ω | (X 0 ω : ℤ) - (Y 0 ω : ℤ) ≥ -1 - 1} = 1 ∧
      8 / 9 ≤ intSurvProb P X Y 2 ∧
      0 < sInf ((fun i ↦ intSurvProb P X Y i) '' Set.Ici 2) *
        P.real {ω | (X 0 ω : ℤ) - (Y 0 ω : ℤ) ≥ -1 - 1} ∧
      ¬ (sInf ((fun i ↦ intSurvProb P X Y i) '' Set.Ici 2) *
          P.real {ω | (X 0 ω : ℤ) - (Y 0 ω : ℤ) ≥ -1 - 1} ≤
        intSurvProb P X Y 0 -
          ∑ i ∈ Finset.Icc 1 1, intSurvProb P X Y i * stepPmf P (X 0) (Y 0) (-(i : ℤ))) := by
  have h02 : (0 : ℕ) ≠ 2 := by omega
  let μp : PMF ℕ := twoPointNatPmf 0 2 h02 (3 / 4) (1 / 4) threeQuarters_add_oneQuarter
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ ↦ μp.toMeasure
  let X : ℕ → (ℕ → ℕ) → ℕ := fun n ω ↦ ω n
  let Y : ℕ → (ℕ → ℕ) → ℕ := fun _ _ ↦ 1
  have hind_eval : iIndepFun (fun i (ω : ℕ → ℕ) ↦ ω i) P :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hY : iIndepFun Y P := hind_eval.comp (fun _ _ ↦ (1 : ℕ)) (fun _ ↦ measurable_const)
  have hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P :=
    indepFun_const_right (X := fun ω n ↦ X n ω) (fun _ ↦ (1 : ℕ))
  have hidX (n : ℕ) : IdentDistrib (X n) (X 0) P P := Measure.identDistrib_eval_infinitePi _ n 0
  have hidY (n : ℕ) : IdentDistrib (Y n) (Y 0) P P :=
    IdentDistrib.refl measurable_const.aemeasurable
  have hsupp (k : ℕ) : ∀ᵐ ω ∂P, ω k = 0 ∨ ω k = 2 :=
    ae_mem_twoPoint_infinitePi h02 threeQuarters_add_oneQuarter k
  have hp0 : 0 < P.real {ω | X 0 ω = 0} := by
    rw [measureReal_def]
    change 0 < (P ((fun ω : ℕ → ℕ ↦ ω 0) ⁻¹' {0})).toReal
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
      Measure.infinitePi_map_eval, μp.toMeasure_apply_singleton 0 (measurableSet_singleton 0)]
    simp [μp, ENNReal.toReal_div]
  obtain ⟨hintX, hEX⟩ := twoPointNatPmf_integral_cast h02 threeQuarters_add_oneQuarter
  have hEX' : ∫ ω, (X 0 ω : ℝ) ∂P = 1 / 2 := by
    change ∫ ω, (ω 0 : ℝ) ∂P = 1 / 2; rw [hEX]; norm_num [ENNReal.toReal_div]
  have hmean : 0 < ∫ ω, (Y 0 ω : ℝ) - (X 0 ω : ℝ) ∂P := by
    rw [show (fun ω ↦ (Y 0 ω : ℝ) - (X 0 ω : ℝ)) = fun ω ↦ 1 - (X 0 ω : ℝ) by simp [Y],
      integral_sub (integrable_const 1) hintX, integral_const, probReal_univ, one_smul, hEX']
    norm_num
  have hdiff0 : intSurvProb P X Y 0 - intSurvProb P X Y 1 * stepPmf P (X 0) (Y 0) (-1) = 0 := by
    have hrec := intSurvProb_eq_sum_stepPmf P hind_eval hY hXY hidX hidY (m := 1)
      (ae_of_all P fun _ ↦ by simp [Y]) 0
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero, Nat.cast_one,
      zero_sub] at hrec
    linarith
  have hge_prob : P.real {ω | (X 0 ω : ℤ) - (Y 0 ω : ℤ) ≥ -1 - 1} = 1 := by
    rw [← probReal_univ (μ := P)]
    refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hsupp 0] with ω h0
    simp only [Set.mem_univ, iff_true, X, Y]
    rcases h0 with h | h <;> simp [h]
  have hsurv2 : 8 / 9 ≤ intSurvProb P X Y 2 := counterexample_surv2_lower
  have hsInf_eq : sInf ((fun i ↦ intSurvProb P X Y i) '' Set.Ici 2) = intSurvProb P X Y 2 :=
    sInf_intSurvProb_Ici P X Y 1
  have hpos_prod : 0 < sInf ((fun i ↦ intSurvProb P X Y i) '' Set.Ici 2) *
      P.real {ω | (X 0 ω : ℤ) - (Y 0 ω : ℤ) ≥ -1 - 1} := by
    rw [hsInf_eq, hge_prob, mul_one]; linarith
  have hnot : ¬ (sInf ((fun i ↦ intSurvProb P X Y i) '' Set.Ici 2) *
      P.real {ω | (X 0 ω : ℤ) - (Y 0 ω : ℤ) ≥ -1 - 1} ≤
      intSurvProb P X Y 0 -
        ∑ i ∈ Finset.Icc 1 1, intSurvProb P X Y i * stepPmf P (X 0) (Y 0) (-(i : ℤ))) := by
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
    linarith
  exact ⟨ℕ → ℕ, inferInstance, P, inferInstance, X, Y, hind_eval, hY, hXY, hidX, hidY,
    fun _ ↦ rfl, hp0, hmean, hdiff0, hge_prob, hsurv2, hpos_prod, hnot⟩

end TailEstimate

end Papers.arxiv_2306_16897
