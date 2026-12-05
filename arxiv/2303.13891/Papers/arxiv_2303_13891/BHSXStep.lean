module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Berger, Diana Conache, Anders
   Johannson, Anders Öberg, "Doeblin measures: uniqueness and mixing properties",
   arXiv:2303.13891, https://arxiv.org/abs/2303.13891. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13891.BHSYMarginal
public import PaperLib.Probability.Coupling.MaximalCoupling
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.MetricSpace.Polish

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli

/-!
# One-Step Conditional `x`-Kernel and Dobrushin Step Kernel for BHS `g`-Chains

One-step conditional `x`-step distribution and Dobrushin maximal-coupling Markov kernel used to
assemble the finite-horizon coupling in `Papers/arxiv_2303_13891/BHSGChainCoupling.lean`:

* `xOfBackward w j`: backward `x`-spin sequence on `ℤ` reading `(w (-j).toNat).2` on `j ≤ 0`.
* `bhsXStepMeasure S \xi y_0 w`: conditional `x_0`-law given `(y_0, w)` whose `Ber(1/2)` mixture
  equals `transferKernel (bhsTransitionFun S \xi)` (`bind_bhsXStepMeasure_eq_transferKernel`) and
  which depends on the past spins only through `majoritySign` on `bhsDependencySet S y site`
  (`bhsXStepMeasure_eq_of_majoritySign`).
* `dobrushinStepKernel hrule`: Markov kernel realizing `dobrushinCoupling` of two one-step `x_0`
  conditionals (`fst_dobrushinStepKernel`, `snd_dobrushinStepKernel`, `swap_dobrushinStepKernel`).
* `bhsPastCondKernel`: regular conditional distribution of `w` given its `y`-past under a
  `T^M`-pushed `g`-chain (`bhsPastCondKernel_comp_eq`).

## Source correspondence

* `main.tex` (Appendix A, `main.tex:1207-1244`):
  * One-step `x_0` conditional given `(y_0, w)` and causal step agreement: `xOfBackward`,
    `bhsXStepMeasure`, `bind_bhsXStepMeasure_eq_transferKernel`,
    `bhsXStepMeasure_eq_of_majoritySign`, `dobrushinStepKernel`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2303_13891

open SymbolicDynamics.FullShift

/-! ### Conditional `x`-Step Measure and Dobrushin Step Kernel -/

section ConditionalXStep

/-- Backward `x`-spin sequence `j ↦ if j ≤ 0 then (w (-j).toNat).2 else false`. -/
@[expose] def xOfBackward (w : ℕ → BHSAlphabet) (j : ℤ) : Bool :=
  if j ≤ 0 then (w (-j).toNat).2 else false

/-- On nonpositive times `j ≤ 0`, `xOfBackward w j` reads `(w (-j).toNat).2`. -/
@[simp]
theorem xOfBackward_of_nonpos {w : ℕ → BHSAlphabet} {j : ℤ} (hj : j ≤ 0) :
    xOfBackward w j = (w (-j).toNat).2 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hj h

/-- One-step conditional distribution of `x_0 : Bool` given `(y_0, w)` under a BHS rule `(S, ξ)`. -/
noncomputable def bhsXStepMeasure (S : (ℕ → Bool) → Finset ℕ) (ξ : (ℕ → Bool) → ℝ)
    (y₀ : Bool) (w : ℕ → BHSAlphabet) : Measure Bool :=
  Measure.sum fun x₀ : Bool ↦
    ENNReal.ofReal (2 * bhsTransitionFun S ξ (prependSymbol (y₀, x₀) w)) • Measure.dirac x₀

lemma isProbabilityMeasure_bhsXStepMeasure {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) (y₀ : Bool) (w : ℕ → BHSAlphabet) :
    IsProbabilityMeasure (bhsXStepMeasure S ξ y₀ w) := by
  refine ⟨?_⟩
  rw [bhsXStepMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun x₀ _ ↦ mul_nonneg zero_le_two
      (hrule.isDoeblinFunction.nonneg _)),
    ← Finset.mul_sum, bhsTransitionFun_sum_x hrule.1 ξ w y₀]
  norm_num

lemma bhsXStepMeasure_singleton (S : (ℕ → Bool) → Finset ℕ) (ξ : (ℕ → Bool) → ℝ)
    (y₀ : Bool) (w : ℕ → BHSAlphabet) (x₀ : Bool) :
    bhsXStepMeasure S ξ y₀ w {x₀} =
      ENNReal.ofReal (2 * bhsTransitionFun S ξ (prependSymbol (y₀, x₀) w)) := by
  rw [bhsXStepMeasure, Measure.sum_apply _ (measurableSet_singleton x₀), tsum_fintype,
    Fintype.sum_bool]
  cases x₀ <;> simp

lemma bind_bhsXStepMeasure_eq_transferKernel {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) (w : ℕ → BHSAlphabet) :
    (ProbabilityTheory.bernoulliMeasure true false fairCoinParam).bind
        (fun y₀ ↦ (bhsXStepMeasure S ξ y₀ w).map (fun x₀ ↦ prependSymbol (y₀, x₀) w)) =
      transferKernel (bhsTransitionFun S ξ) hrule.isDoeblinFunction w := by
  let g := bhsTransitionFun S ξ
  let hg := hrule.isDoeblinFunction
  have hmeas_y₀ : Measurable
      (fun y₀ : Bool ↦ (bhsXStepMeasure S ξ y₀ w).map (fun x₀ ↦ prependSymbol (y₀, x₀) w)) :=
    Measurable.of_discrete
  ext s hs
  rw [Measure.bind_apply hs hmeas_y₀.aemeasurable, lintegral_fintype]
  have hterm : ∀ y₀ : Bool,
      ((bhsXStepMeasure S ξ y₀ w).map (fun x₀ ↦ prependSymbol (y₀, x₀) w)) s *
        ProbabilityTheory.bernoulliMeasure true false fairCoinParam {y₀} =
      ∑ x₀ : Bool, (ENNReal.ofReal (g (prependSymbol (y₀, x₀) w)) •
        Measure.dirac (prependSymbol (y₀, x₀) w)) s := by
    intro y₀
    rw [Measure.map_apply Measurable.of_discrete hs, bhsXStepMeasure,
      Measure.sum_apply _ (Measurable.of_discrete hs), tsum_fintype,
      bernoulliMeasure_fairCoinParam_singleton y₀, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (Measurable.of_discrete hs),
      Measure.dirac_apply' _ hs]
    by_cases hx : prependSymbol (y₀, x₀) w ∈ s
    · have hmul : ENNReal.ofReal (2 * g (prependSymbol (y₀, x₀) w)) * (1 / 2 : ℝ≥0∞) =
          ENNReal.ofReal (g (prependSymbol (y₀, x₀) w)) := by
        have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        rw [hhalf, ← ENNReal.ofReal_mul (mul_nonneg zero_le_two (hg.nonneg _))]
        congr 1; ring
      have hx' : x₀ ∈ (fun x₀ ↦ prependSymbol (y₀, x₀) w) ⁻¹' s := hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, Pi.one_apply, Pi.one_apply,
        mul_one, mul_one]
      exact hmul
    · simp [hx]
  simp_rw [hterm]
  rw [transferKernel_apply, Measure.sum_apply _ hs, tsum_fintype, Fintype.sum_prod_type]

lemma bhsXStepMeasure_eq_of_majoritySign {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) {y : ℤ → Bool} {site : ℤ}
    (y₀ : Bool) {w₁ w₂ : ℕ → BHSAlphabet}
    (hy₁ : ∀ d : ℕ, (w₁ d).1 = y (site - 1 - (d : ℤ)))
    (hy₂ : ∀ d : ℕ, (w₂ d).1 = y (site - 1 - (d : ℤ)))
    (hmaj : majoritySign (fun t : ℤ ↦ if t < site then (w₁ (site - 1 - t).toNat).2 else false)
        (bhsDependencySet S y site) =
      majoritySign (fun t : ℤ ↦ if t < site then (w₂ (site - 1 - t).toNat).2 else false)
        (bhsDependencySet S y site)) :
    bhsXStepMeasure S ξ y₀ w₁ = bhsXStepMeasure S ξ y₀ w₂ := by
  let yTail : ℕ → Bool := fun k ↦ y (site - 1 - (k : ℤ))
  have hspin : ∀ (x₀ : Bool) (w : ℕ → BHSAlphabet),
      spinSum (fun k ↦ (prependSymbol (y₀, x₀) w k).2) (S yTail) =
      spinSum (fun t : ℤ ↦ if t < site then (w (site - 1 - t).toNat).2 else false)
        (bhsDependencySet S y site) := by
    intro x₀ w
    rw [bhsDependencySet_def, spinSum_def, spinSum_def,
      Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := fun h0 ↦ hrule.1 yTail (h0 ▸ hd)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    have hsite : site - ((m + 1 : ℕ) : ℤ) < site := by omega
    have hidx : (site - 1 - (site - ((m + 1 : ℕ) : ℤ))).toNat = m := by omega
    change (if (w m).2 then (1 : ℤ) else -1) =
      if (if site - ((m + 1 : ℕ) : ℤ) < site
        then (w (site - 1 - (site - ((m + 1 : ℕ) : ℤ))).toNat).2 else false) then 1 else -1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsite h), hidx]
  refine Measure.ext_of_singleton fun x₀ ↦ ?_
  rw [bhsXStepMeasure_singleton, bhsXStepMeasure_singleton]
  congr 2
  simp only [bhsTransitionFun_def]
  have ht1 : (fun k : ℕ ↦ (prependSymbol (y₀, x₀) w₁ (k + 1)).1) = yTail := funext hy₁
  have ht2 : (fun k : ℕ ↦ (prependSymbol (y₀, x₀) w₂ (k + 1)).1) = yTail := funext hy₂
  rw [ht1, ht2]
  by_cases hS : S yTail = ∅
  · simp [hS]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS, ite_eq_right_iff.mpr fun h ↦ absurd h hS,
      hspin x₀ w₁, hspin x₀ w₂]
    simp only [prependSymbol_zero]
    set s₁ := spinSum (fun t : ℤ ↦ if t < site then (w₁ (site - 1 - t).toNat).2 else false)
      (bhsDependencySet S y site)
    set s₂ := spinSum (fun t : ℤ ↦ if t < site then (w₂ (site - 1 - t).toNat).2 else false)
      (bhsDependencySet S y site)
    dsimp only [majoritySign_def] at hmaj
    change Int.sign s₁ = Int.sign s₂ at hmaj
    rcases lt_trichotomy s₁ 0 with hs1 | hs1 | hs1 <;>
      rcases lt_trichotomy s₂ 0 with hs2 | hs2 | hs2
    · cases x₀ <;> simp [hs1, hs2, not_lt.mpr hs1.le, not_lt.mpr hs2.le]
    · simp [hs2, Int.sign_eq_neg_one_of_neg hs1] at hmaj
    · simp [Int.sign_eq_neg_one_of_neg hs1, Int.sign_eq_one_of_pos hs2] at hmaj
    · simp [hs1, Int.sign_eq_neg_one_of_neg hs2] at hmaj
    · cases x₀ <;> simp [hs1, hs2]
    · simp [hs1, Int.sign_eq_one_of_pos hs2] at hmaj
    · simp [Int.sign_eq_one_of_pos hs1, Int.sign_eq_neg_one_of_neg hs2] at hmaj
    · simp [hs2, Int.sign_eq_one_of_pos hs1] at hmaj
    · cases x₀ <;> simp [hs1, hs2, not_lt.mpr hs1.le, not_lt.mpr hs2.le]

lemma measurable_bhsXStepMeasure_singleton {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) (u : Bool) :
    Measurable (fun q : Bool × (ℕ → BHSAlphabet) ↦ bhsXStepMeasure S ξ q.1 q.2 {u}) := by
  have heq : (fun q : Bool × (ℕ → BHSAlphabet) ↦ bhsXStepMeasure S ξ q.1 q.2 {u}) =
      fun q ↦ ENNReal.ofReal (2 * bhsTransitionFun S ξ (prependSymbol (q.1, u) q.2)) := by
    ext q; exact bhsXStepMeasure_singleton S ξ q.1 q.2 u
  rw [heq]
  refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
  refine hrule.isDoeblinFunction.continuous.measurable.comp ?_
  refine measurable_pi_iff.mpr fun i ↦ ?_
  cases i with
  | zero => exact measurable_fst.prodMk measurable_const
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

lemma measurable_prependSymbol_pair {A : Type*} [MeasurableSpace A] :
    Measurable (fun p : A × (ℕ → A) ↦ prependSymbol p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  cases i with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

lemma measurable_map_bhsXStepMeasure_apply {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) {E : Set (ℕ → BHSAlphabet)}
    (hE : MeasurableSet E) :
    Measurable (fun q : (ℕ → BHSAlphabet) × Bool ↦
      ((bhsXStepMeasure S ξ q.2 q.1).map (fun x₀ ↦ prependSymbol (q.2, x₀) q.1)) E) := by
  classical
  have heq : (fun q : (ℕ → BHSAlphabet) × Bool ↦
      ((bhsXStepMeasure S ξ q.2 q.1).map (fun x₀ ↦ prependSymbol (q.2, x₀) q.1)) E) =
      fun q ↦ ∑ x₀ : Bool, E.indicator
        (fun z ↦ ENNReal.ofReal (2 * bhsTransitionFun S ξ z)) (prependSymbol (q.2, x₀) q.1) := by
    ext q
    rw [Measure.map_apply Measurable.of_discrete hE, bhsXStepMeasure,
      Measure.sum_apply _ (Measurable.of_discrete hE), tsum_fintype]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (Measurable.of_discrete hE)]
    by_cases hx : prependSymbol (q.2, x₀) q.1 ∈ E
    · have hx' : x₀ ∈ (fun x₀ ↦ prependSymbol (q.2, x₀) q.1) ⁻¹' E := hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    · have hx' : x₀ ∉ (fun x₀ ↦ prependSymbol (q.2, x₀) q.1) ⁻¹' E := hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx, mul_zero]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun x₀ _ ↦ ?_
  have hf : Measurable (fun z : ℕ → BHSAlphabet ↦
      E.indicator (fun z ↦ ENNReal.ofReal (2 * bhsTransitionFun S ξ z)) z) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.mul hrule.isDoeblinFunction.continuous.measurable)).indicator hE
  exact hf.comp (measurable_prependSymbol_pair.comp
    ((measurable_snd.prodMk measurable_const).prodMk measurable_fst))

private lemma measure_finset_eq_sum_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (s : Finset α) :
    μ (s : Set α) = ∑ x ∈ s, μ {x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      measure_union (Set.disjoint_singleton_left.mpr (by simpa using ha)) s.measurableSet,
      Finset.sum_insert ha, ih]

private lemma dobrushinCoupling_bool_singleton (μ ν : Measure Bool)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (bb : Bool × Bool) :
    ProbabilityTheory.dobrushinCoupling μ ν {bb} =
      (if bb.1 = bb.2 then min (μ {bb.1}) (ν {bb.1}) else 0) +
        (∑ u : Bool, (μ {u} - min (μ {u}) (ν {u})))⁻¹ *
          ((μ {bb.1} - min (μ {bb.1}) (ν {bb.1})) *
            (ν {bb.2} - min (μ {bb.2}) (ν {bb.2}))) := by
  have hmin : ∀ u : Bool, (μ ⊓ ν) {u} = min (μ {u}) (ν {u}) := by
    intro u
    rw [Measure.inf_apply (measurableSet_singleton u)]
    refine le_antisymm ?_ ?_
    · exact le_min (sInf_le ⟨{u}, by simp⟩) (sInf_le ⟨∅, by simp⟩)
    · refine le_sInf fun m ⟨t, hm⟩ ↦ ?_
      rw [hm]; by_cases hu : u ∈ t <;> simp [hu]
  have hsub₁ : ∀ u : Bool, (μ - (μ ⊓ ν)) {u} = μ {u} - min (μ {u}) (ν {u}) := by
    intro u
    have hle : μ ⊓ ν ≤ μ := inf_le_left
    have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le _ hle
    rw [Measure.sub_apply (measurableSet_singleton u) hle, hmin u]
  have hsub₂ : ∀ u : Bool, (ν - (μ ⊓ ν)) {u} = ν {u} - min (μ {u}) (ν {u}) := by
    intro u
    have hle : μ ⊓ ν ≤ ν := inf_le_right
    have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le _ hle
    rw [Measure.sub_apply (measurableSet_singleton u) hle, hmin u]
  rw [dobrushinCoupling_def, add_apply, smul_apply, smul_eq_mul,
    Measure.diagonalCoupling_apply _ (measurableSet_singleton bb)]
  have hdiag_pre : {x : Bool | (x, x) ∈ ({bb} : Set (Bool × Bool))} =
      if bb.1 = bb.2 then {bb.1} else ∅ := by
    ext x
    by_cases h : bb.1 = bb.2
    · simp [h, Prod.ext_iff]
    · simp only [mem_ofPred_eq, mem_singleton_iff, Prod.ext_iff, h, ↓reduceIte,
        mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; exact h (h1 ▸ h2)
  have huniv_sub : (μ - (μ ⊓ ν)) Set.univ = ∑ u : Bool, (μ {u} - min (μ {u}) (ν {u})) := by
    rw [← Finset.coe_univ, measure_finset_eq_sum_singleton]
    exact Finset.sum_congr rfl fun u _ ↦ hsub₁ u
  have hprod_sing : ((μ - (μ ⊓ ν)).prod (ν - (μ ⊓ ν))) {bb} =
      (μ {bb.1} - min (μ {bb.1}) (ν {bb.1})) * (ν {bb.2} - min (μ {bb.2}) (ν {bb.2})) := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, hsub₁ bb.1, hsub₂ bb.2]
  rw [hdiag_pre, huniv_sub, hprod_sing]
  by_cases hbb : bb.1 = bb.2
  · simp [hbb, hmin]
  · simp [hbb]

private lemma measurable_dobrushinStepKernel_singleton {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) (bb : Bool × Bool) :
    Measurable (fun q : Bool × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) ↦
      ProbabilityTheory.dobrushinCoupling
        (bhsXStepMeasure S ξ q.1 q.2.1) (bhsXStepMeasure S ξ q.1 q.2.2) {bb}) := by
  let f₁ : (Bool × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)) → Bool → ℝ≥0∞ :=
    fun q u ↦ ENNReal.ofReal (2 * bhsTransitionFun S ξ (prependSymbol (q.1, u) q.2.1))
  let f₂ : (Bool × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)) → Bool → ℝ≥0∞ :=
    fun q u ↦ ENNReal.ofReal (2 * bhsTransitionFun S ξ (prependSymbol (q.1, u) q.2.2))
  have hf₁ : ∀ u : Bool, Measurable (fun q ↦ f₁ q u) := fun u ↦
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (hrule.isDoeblinFunction.continuous.measurable.comp
        (measurable_prependSymbol_pair.comp ((measurable_fst.prodMk measurable_const).prodMk
          (measurable_fst.comp measurable_snd)))))
  have hf₂ : ∀ u : Bool, Measurable (fun q ↦ f₂ q u) := fun u ↦
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (hrule.isDoeblinFunction.continuous.measurable.comp
        (measurable_prependSymbol_pair.comp ((measurable_fst.prodMk measurable_const).prodMk
          (measurable_snd.comp measurable_snd)))))
  have heq : (fun q : Bool × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) ↦
      ProbabilityTheory.dobrushinCoupling
        (bhsXStepMeasure S ξ q.1 q.2.1) (bhsXStepMeasure S ξ q.1 q.2.2) {bb}) =
      fun q ↦
        (if bb.1 = bb.2 then min (f₁ q bb.1) (f₂ q bb.1) else 0) +
          (∑ u : Bool, (f₁ q u - min (f₁ q u) (f₂ q u)))⁻¹ *
            ((f₁ q bb.1 - min (f₁ q bb.1) (f₂ q bb.1)) *
              (f₂ q bb.2 - min (f₁ q bb.2) (f₂ q bb.2))) := by
    funext q
    have := isProbabilityMeasure_bhsXStepMeasure hrule q.1 q.2.1
    have := isProbabilityMeasure_bhsXStepMeasure hrule q.1 q.2.2
    simpa only [bhsXStepMeasure_singleton] using
      dobrushinCoupling_bool_singleton (bhsXStepMeasure S ξ q.1 q.2.1)
        (bhsXStepMeasure S ξ q.1 q.2.2) bb
  rw [heq]
  have hdiag : Measurable (fun q : Bool × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) ↦
      if bb.1 = bb.2 then min (f₁ q bb.1) (f₂ q bb.1) else 0) := by
    by_cases hbb : bb.1 = bb.2
    · simpa [hbb] using (hf₁ bb.1).min (hf₂ bb.1)
    · simp [hbb]
  have hsub₁ : ∀ u : Bool, Measurable (fun q ↦ f₁ q u - min (f₁ q u) (f₂ q u)) := fun u ↦
    (hf₁ u).sub ((hf₁ u).min (hf₂ u))
  have hsub₂ : ∀ u : Bool, Measurable (fun q ↦ f₂ q u - min (f₁ q u) (f₂ q u)) := fun u ↦
    (hf₂ u).sub ((hf₁ u).min (hf₂ u))
  have hsum : Measurable (fun q ↦ ∑ u : Bool, (f₁ q u - min (f₁ q u) (f₂ q u))) :=
    Finset.measurable_sum _ fun u _ ↦ hsub₁ u
  have hprod : Measurable (fun q ↦
      (f₁ q bb.1 - min (f₁ q bb.1) (f₂ q bb.1)) *
        (f₂ q bb.2 - min (f₁ q bb.2) (f₂ q bb.2))) :=
    (hsub₁ bb.1).mul (hsub₂ bb.2)
  exact hdiag.add (hsum.inv.mul hprod)

/-- Markov kernel coupling the two conditional `x_0` laws via `dobrushinCoupling`. -/
noncomputable def dobrushinStepKernel {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) :
    Kernel (Bool × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)) (Bool × Bool) where
  toFun q := ProbabilityTheory.dobrushinCoupling
    (bhsXStepMeasure S ξ q.1 q.2.1) (bhsXStepMeasure S ξ q.1 q.2.2)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun E _ ↦ ?_
    let E_fin : Finset (Bool × Bool) := Finset.univ.filter (· ∈ E)
    have hE_eq : E = (E_fin : Set (Bool × Bool)) := by ext bb; simp [E_fin]
    have hsum : (fun q : Bool × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) ↦
        ProbabilityTheory.dobrushinCoupling
          (bhsXStepMeasure S ξ q.1 q.2.1) (bhsXStepMeasure S ξ q.1 q.2.2) E) =
        fun q ↦ ∑ bb ∈ E_fin, ProbabilityTheory.dobrushinCoupling
          (bhsXStepMeasure S ξ q.1 q.2.1) (bhsXStepMeasure S ξ q.1 q.2.2) {bb} := by
      ext q
      conv_lhs => rw [hE_eq, measure_finset_eq_sum_singleton]
    rw [hsum]
    exact Finset.measurable_sum E_fin fun bb _ ↦
      measurable_dobrushinStepKernel_singleton hrule bb

lemma dobrushinStepKernel_apply {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (q : Bool × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)) :
    dobrushinStepKernel hrule q =
      ProbabilityTheory.dobrushinCoupling
        (bhsXStepMeasure S ξ q.1 q.2.1) (bhsXStepMeasure S ξ q.1 q.2.2) := by
  dsimp only [dobrushinStepKernel]
  rfl

lemma isMarkovKernel_dobrushinStepKernel {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) :
    IsMarkovKernel (dobrushinStepKernel hrule) where
  isProbabilityMeasure q := by
    have := isProbabilityMeasure_bhsXStepMeasure hrule q.1 q.2.1
    have := isProbabilityMeasure_bhsXStepMeasure hrule q.1 q.2.2
    exact instIsProbabilityMeasureDobrushinCoupling _ _

lemma fst_dobrushinStepKernel {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (q : Bool × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)) :
    (dobrushinStepKernel hrule q).fst = bhsXStepMeasure S ξ q.1 q.2.1 := by
  have := isProbabilityMeasure_bhsXStepMeasure hrule q.1 q.2.1
  have := isProbabilityMeasure_bhsXStepMeasure hrule q.1 q.2.2
  have hc := isCoupling_dobrushinCoupling
    (μ := bhsXStepMeasure S ξ q.1 q.2.1) (ν := bhsXStepMeasure S ξ q.1 q.2.2)
    (by rw [measure_univ, measure_univ])
  exact hc.fst_eq

lemma swap_dobrushinStepKernel {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (q : Bool × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)) :
    (dobrushinStepKernel hrule q).map Prod.swap =
      dobrushinStepKernel hrule (q.1, q.2.2, q.2.1) := by
  have := isProbabilityMeasure_bhsXStepMeasure hrule q.1 q.2.1
  have := isProbabilityMeasure_bhsXStepMeasure hrule q.1 q.2.2
  exact (dobrushinCoupling_swap (by rw [measure_univ, measure_univ])).symm

end ConditionalXStep

/-! ### Conditional Past Distribution and Finite Bernoulli Marginals -/

section PastConditional

lemma measurable_pi_y_bhs :
    Measurable (fun w : ℕ → BHSAlphabet ↦ fun d : ℕ ↦ (w d).1) :=
  measurable_pi_iff.mpr fun d ↦ measurable_fst.comp (measurable_pi_apply d)

/-- Regular conditional distribution of `w : ℕ → BHSAlphabet` given its `y`-coordinates. -/
noncomputable def bhsPastCondKernel (ν : Measure (ℕ → BHSAlphabet)) [IsFiniteMeasure ν] :
    Kernel (ℕ → Bool) (ℕ → BHSAlphabet) :=
  ProbabilityTheory.condDistrib id (fun w : ℕ → BHSAlphabet ↦ fun d : ℕ ↦ (w d).1) ν

lemma isMarkovKernel_bhsPastCondKernel (ν : Measure (ℕ → BHSAlphabet)) [IsFiniteMeasure ν] :
    IsMarkovKernel (bhsPastCondKernel ν) := by
  dsimp only [bhsPastCondKernel]
  infer_instance

private lemma map_shift_iterate_bernoulliHomMeasure (M : ℕ) :
    (bernoulliHomMeasure ℕ fairCoinParam).map ((TauCeti.Probability.shift Bool)^[M]) =
      bernoulliHomMeasure ℕ fairCoinParam := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def]
  exact ((MeasureTheory.measurePreserving_shift_infinitePi
    (bernoulliMeasure true false fairCoinParam)).iterate M).map_eq

lemma map_y_shift_iterate_isGChain {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {μ : Measure (ℕ → BHSAlphabet)}
    (hμ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ) (M : ℕ) :
    (μ.map ((TauCeti.Probability.shift BHSAlphabet)^[M])).map (fun w d ↦ (w d).1) =
      bernoulliHomMeasure ℕ fairCoinParam := by
  rw [Measure.map_map measurable_pi_y_bhs (TauCeti.Probability.measurable_shift.iterate M)]
  have hcomp : (fun w : ℕ → BHSAlphabet ↦ fun d ↦ (w d).1) ∘
      ((TauCeti.Probability.shift BHSAlphabet)^[M]) =
      (TauCeti.Probability.shift Bool)^[M] ∘ (fun w d ↦ (w d).1) := by
    ext w d; simp [shift_iterate_apply]
  rw [hcomp, ← Measure.map_map (TauCeti.Probability.measurable_shift.iterate M)
      measurable_pi_y_bhs, isGChain_map_y hrule hμ, map_shift_iterate_bernoulliHomMeasure]

lemma bhsPastCondKernel_comp_eq {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {μ : Measure (ℕ → BHSAlphabet)}
    (hμ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ) (M : ℕ) :
    let ν := μ.map ((TauCeti.Probability.shift BHSAlphabet)^[M])
    let : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply (TauCeti.Probability.measurable_shift.iterate M) MeasurableSet.univ,
        preimage_univ, (hμ.1).measure_univ]⟩
    (bernoulliHomMeasure ℕ fairCoinParam) ⊗ₘ bhsPastCondKernel ν =
      ν.map (fun w ↦ ((fun d ↦ (w d).1), w)) := by
  intro ν
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply (TauCeti.Probability.measurable_shift.iterate M) MeasurableSet.univ,
      preimage_univ, (hμ.1).measure_univ]⟩
  have hν_y := map_y_shift_iterate_isGChain hrule hμ M
  rw [← hν_y]
  exact compProd_map_condDistrib measurable_pi_y_bhs.aemeasurable measurable_id.aemeasurable

lemma lintegral_bhsPastCondKernel_eq {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {μ : Measure (ℕ → BHSAlphabet)}
    (hμ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ) (M : ℕ)
    {E : Set (ℕ → BHSAlphabet)} (hE : MeasurableSet E) :
    let ν := μ.map ((TauCeti.Probability.shift BHSAlphabet)^[M])
    let : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply (TauCeti.Probability.measurable_shift.iterate M) MeasurableSet.univ,
        preimage_univ, (hμ.1).measure_univ]⟩
    ∫⁻ yp : ℕ → Bool, bhsPastCondKernel ν yp E ∂(bernoulliHomMeasure ℕ fairCoinParam) = ν E := by
  intro ν
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply (TauCeti.Probability.measurable_shift.iterate M) MeasurableSet.univ,
      preimage_univ, (hμ.1).measure_univ]⟩
  have hc := condDistrib_comp_map measurable_pi_y_bhs.aemeasurable measurable_id.aemeasurable
    (μ := ν)
  rw [map_y_shift_iterate_isGChain hrule hμ M] at hc
  have hcE := congrArg (fun m : Measure (ℕ → BHSAlphabet) ↦ m E) hc
  rw [Measure.bind_apply hE (Kernel.measurable _).aemeasurable] at hcE
  simpa [bhsPastCondKernel, ν] using hcE

lemma map_splitZero_sub_bernoulliHomMeasure (M k : ℕ) (hk : k < M) :
    (bernoulliHomMeasure (Fin (M - k)) fairCoinParam).map
        (fun v : Fin (M - k) → Bool ↦
          (v ⟨0, by omega⟩, fun i : Fin (M - (k + 1)) ↦ v ⟨i.1 + 1, by omega⟩)) =
      (bernoulliMeasure true false fairCoinParam).prod
        (bernoulliHomMeasure (Fin (M - (k + 1))) fairCoinParam) := by
  refine Measure.ext_of_singleton fun q ↦ ?_
  rcases q with ⟨b, u⟩
  let v₀ : Fin (M - k) → Bool := fun j ↦
    if hj : j.1 = 0 then b else u ⟨j.1 - 1, by omega⟩
  have hpre : (fun v : Fin (M - k) → Bool ↦
      (v ⟨0, by omega⟩, fun i : Fin (M - (k + 1)) ↦ v ⟨i.1 + 1, by omega⟩)) ⁻¹' {(b, u)} =
      {v₀} := by
    ext v
    simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hv0, hvu⟩
      ext ⟨j, hj⟩
      by_cases hj0 : j = 0
      · subst hj0; simpa [v₀] using hv0
      · have hju := congrFun hvu ⟨j - 1, by omega⟩
        simp only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)] at hju
        simpa [v₀, hj0] using hju
    · rintro rfl
      refine ⟨by simp [v₀], funext fun i ↦ ?_⟩
      simp [v₀]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (b, u)), hpre,
    bernoulliHomMeasure_fin_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    bernoulliMeasure_fairCoinParam_singleton, bernoulliHomMeasure_fin_singleton]
  have hmk : M - k = (M - (k + 1)) + 1 := by omega
  rw [hmk, pow_succ']

end PastConditional

end Papers.arxiv_2303_13891
