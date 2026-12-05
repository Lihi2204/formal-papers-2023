module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Lando, Sirio Legramanti,
   "Bootstrap-based tests for the total time on test and the excess wealth orders",
   arXiv:2310.13339, https://arxiv.org/abs/2310.13339, DOI:
   https://doi.org/10.1016/j.jspi.2025.106315. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13339.BootstrapPower
public import Papers.arxiv_2310_13339.Section6Distributions
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
public import PaperLib.Probability.Distributions.GeneralizedBetaPrime

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Probability.Independence.InfinitePi

/-!
# Unconditional Joint-Hypothesis Witnesses for Bootstrap Power Consistency

Constructs unconditional, non-degenerate joint-hypothesis witnesses under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) for all headline power-consistency theorems in
`Papers.«arxiv-2310.13339».BootstrapPower` (`prop_1_part2_*`, `prop_2_part2_*`, `prop_3_part2_*`),
under both `SatisfiesAss1HalfLine` and `SatisfiesAss1Real`:

- Two-sample half-line witnesses (`Exp(2)` vs `Exp(1)`): `SatisfiesAss1HalfLine`,
  `¬ TttOrderDom (expMeasure 2) (expMeasure 1)`, `¬ ExcessWealthDom (expMeasure 2) (expMeasure 1)`,
  and asymptotic power `1` under both independent and matched-pairs bootstrap on concrete
  `Measure.infinitePi` triangular arrays (`n k = k + 1`, `m k = k + 1`).
- Two-sample global-`ℝ` witnesses (`W(2, 1)` vs `W(2, 2)`): `SatisfiesAss1Real`,
  `¬ TttOrderDom (weibullMeasure 2 1) (weibullMeasure 2 2)`,
  `¬ ExcessWealthDom (weibullMeasure 2 1) (weibullMeasure 2 2)`, and asymptotic power `1` under
  both bootstrap schemes on concrete `Measure.infinitePi` arrays.
- One-sample NBUE witnesses: `SM(4, 1, 1)` for `SatisfiesAss1HalfLine` and `SM(2, 2, 1)` for
  `SatisfiesAss1Real`, combining `¬ IsNBUE` (`not_isNBUE_singhMaddalaMeasure`) with
  `prop_2_part2_*` and `prop_2_part2_centered_*` on concrete `Measure.infinitePi` arrays.
-/

public section

namespace Papers.arxiv_2310_13339

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped unitInterval ENNReal Topology

/-! ### Private helpers for `Measure.infinitePi` arrays -/

private lemma indepFun_fst_of_indepFun {Ω₁ Ω₂ β γ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace β] [MeasurableSpace γ]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f : Ω₁ → β} {g : Ω₁ → γ} (hf : Measurable f) (hg : Measurable g) (hfg : IndepFun f g P₁) :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ f ω.1) (fun ω : Ω₁ × Ω₂ ↦ g ω.1) (P₁.prod P₂) := by
  change (f ∘ Prod.fst) ⟂ᵢ[P₁.prod P₂] (g ∘ Prod.fst)
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp measurable_fst).aemeasurable
    (hg.comp measurable_fst).aemeasurable,
    ← Measure.map_map hf measurable_fst, ← Measure.map_map hg measurable_fst,
    show (fun ω : Ω₁ × Ω₂ ↦ ((f ∘ Prod.fst) ω, (g ∘ Prod.fst) ω)) =
      (fun x : Ω₁ ↦ (f x, g x)) ∘ Prod.fst from rfl,
    ← Measure.map_map (hf.prodMk hg) measurable_fst, measurePreserving_fst.map_eq]
  exact hfg.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable

private lemma indepFun_snd_of_indepFun {Ω₁ Ω₂ β γ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace β] [MeasurableSpace γ]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f : Ω₂ → β} {g : Ω₂ → γ} (hf : Measurable f) (hg : Measurable g) (hfg : IndepFun f g P₂) :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ f ω.2) (fun ω : Ω₁ × Ω₂ ↦ g ω.2) (P₁.prod P₂) := by
  change (f ∘ Prod.snd) ⟂ᵢ[P₁.prod P₂] (g ∘ Prod.snd)
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp measurable_snd).aemeasurable
    (hg.comp measurable_snd).aemeasurable,
    ← Measure.map_map hf measurable_snd, ← Measure.map_map hg measurable_snd,
    show (fun ω : Ω₁ × Ω₂ ↦ ((f ∘ Prod.snd) ω, (g ∘ Prod.snd) ω)) =
      (fun x : Ω₂ ↦ (f x, g x)) ∘ Prod.snd from rfl,
    ← Measure.map_map (hf.prodMk hg) measurable_snd, measurePreserving_snd.map_eq]
  exact hfg.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable

private lemma tendsto_resampleRate_succ :
    Tendsto (fun k : ℕ ↦ resampleRate (k + 1) (k + 1)) atTop atTop :=
  (((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).atTop_mul_const
    (by norm_num : (0 : ℝ) < 1 / 2)).congr fun k ↦ by
      dsimp only [Function.comp_def]
      rw [resampleRate_def]
      exact (eq_div_iff (by positivity)).mpr (by ring)

private lemma infinitePi_array_facts (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    let n : ℕ → ℕ := fun k ↦ k + 1
    let X : ∀ k, Fin (n k) → (ℕ → ℝ) → ℝ := fun _ i ω ↦ ω i.1
    IsProbabilityMeasure P ∧ Tendsto n atTop atTop ∧ (∀ k, 1 ≤ n k) ∧
    (∀ k i, Measurable (X k i)) ∧ (∀ k i, P.map (X k i) = μ) ∧
    (∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) := by
  refine ⟨inferInstance, tendsto_add_atTop_nat 1, fun _ ↦ Nat.le_add_left 1 _,
    fun _ i ↦ measurable_pi_apply i.1, fun _ i ↦ Measure.infinitePi_map_eval _ i.1, ?_⟩
  intro k i j hij
  exact (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)).indepFun
    (Fin.val_ne_of_ne hij)

private lemma infinitePi_prod_array_facts (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    let P : Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
      (Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)
    let n : ℕ → ℕ := fun k ↦ k + 1
    let X : ∀ k, Fin (n k) → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun _ i ω ↦ ω.1 i.1
    let Y : ∀ k, Fin (n k) → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun _ j ω ↦ ω.2 j.1
    IsProbabilityMeasure P ∧ Tendsto n atTop atTop ∧
    Tendsto (fun k ↦ resampleRate (n k) (n k)) atTop atTop ∧ (∀ k, 1 ≤ n k) ∧
    (∀ k i, Measurable (X k i)) ∧ (∀ k i, P.map (X k i) = μ) ∧
    (∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) ∧
    (∀ k j, Measurable (Y k j)) ∧ (∀ k j, P.map (Y k j) = ν) ∧
    (∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P) := by
  refine ⟨inferInstance, tendsto_add_atTop_nat 1, tendsto_resampleRate_succ,
    fun _ ↦ Nat.le_add_left 1 _,
    fun _ i ↦ (measurable_pi_apply i.1).comp measurable_fst, ?_, ?_,
    fun _ j ↦ (measurable_pi_apply j.1).comp measurable_snd, ?_, ?_⟩
  · intro k i
    dsimp only
    rw [show (fun ω : (ℕ → ℝ) × (ℕ → ℝ) ↦ ω.1 i.1) =
        (fun x : ℕ → ℝ ↦ x i.1) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply i.1) measurable_fst,
      measurePreserving_fst.map_eq, Measure.infinitePi_map_eval]
  · intro k i j hij
    exact indepFun_fst_of_indepFun (measurable_pi_apply i.1) (measurable_pi_apply j.1)
      ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)).indepFun
        (Fin.val_ne_of_ne hij))
  · intro k j
    dsimp only
    rw [show (fun ω : (ℕ → ℝ) × (ℕ → ℝ) ↦ ω.2 j.1) =
        (fun x : ℕ → ℝ ↦ x j.1) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply j.1) measurable_snd,
      measurePreserving_snd.map_eq, Measure.infinitePi_map_eval]
  · intro k i j hij
    exact indepFun_snd_of_indepFun (measurable_pi_apply i.1) (measurable_pi_apply j.1)
      ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).indepFun
        (Fin.val_ne_of_ne hij))

/-! ### Half-line two-sample witnesses (`expMeasure 2` vs `expMeasure 1`) -/

/-- Any exponential law `expMeasure r` (`0 < r`) with density `x ↦ r * Real.exp (-r * x)`
satisfies Assumption 1 on the half-line `[0, ∞)`. -/
theorem satisfiesAss1HalfLine_expMeasure {r : ℝ} (hr : 0 < r) :
    SatisfiesAss1HalfLine (expMeasure r) (fun x ↦ r * Real.exp (-r * x)) where
  isProb := isProbabilityMeasure_expMeasure hr
  support_nonneg := by
    have hpos : ∀ᵐ x ∂expMeasure r, 0 < x := TauCeti.Probability.ae_pos_expMeasure r
    exact measure_mono_null (fun x hx ↦ not_lt.mpr (Set.mem_Iio.mp hx).le) (ae_iff.mp hpos)
  cdf_zero := by
    rw [cdf_expMeasure_eq hr]
    simp
  eq_withDensity := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity r]
    congr 1
    ext x
    simp [exponentialPDF_eq, neg_mul]
  contDiffOn_cdf := by
    have hsmooth : ContDiff ℝ 1 (fun x : ℝ ↦ 1 - Real.exp (-r * x)) := by fun_prop
    refine hsmooth.contDiffOn.congr fun x hx ↦ ?_
    rw [cdf_expMeasure_eq hr, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ici.mp hx) h, neg_mul]
  hasDerivWithinAt_cdf := fun x hx ↦ by
    have hderiv' : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-r * t)) (r * Real.exp (-r * x)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -r * t) (-r) x := by
        simpa using (hasDerivAt_id x).const_mul (-r)
      exact (h1.exp.const_sub (1 : ℝ)).congr_deriv (by ring)
    refine hderiv'.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [cdf_expMeasure_eq hr, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ici.mp hy) h,
        neg_mul]
    · rw [cdf_expMeasure_eq hr, ite_eq_left_iff.mpr fun h ↦ absurd hx h, neg_mul]
  continuousOn_density := by fun_prop
  pos_density := fun x _ ↦ mul_pos hr (Real.exp_pos (-r * x))
  finite_moment_two_add := by
    refine ⟨1, one_pos, ?_⟩
    have hint : Integrable (fun x : ℝ ↦ x ^ 3) (expMeasure r) :=
      TauCeti.Probability.integrable_pow_expMeasure hr 3
    refine hint.congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
    rw [abs_of_pos hx]
    norm_num

/-- `expMeasure 2` does not dominate `expMeasure 1` in the TTT order, since
`T_{Exp(1)}(1) = 1 > 1 / 2 = T_{Exp(2)}(1)`. -/
theorem not_tttOrderDom_expMeasure_two_one :
    ¬ TttOrderDom (expMeasure 2) (expMeasure 1) := by
  intro hdom
  have hle := (tttOrderDom_iff _ _).mp hdom 1 ⟨zero_le_one, le_rfl⟩
  rw [tttTransform_expMeasure (r := 2) (by norm_num) ⟨zero_le_one, le_rfl⟩,
    tttTransform_expMeasure (r := 1) one_pos ⟨zero_le_one, le_rfl⟩] at hle
  norm_num at hle

/-- `expMeasure 2` does not dominate `expMeasure 1` in the excess wealth order, since
`W_{Exp(1)}(0) = 1 > 1 / 2 = W_{Exp(2)}(0)`. -/
theorem not_excessWealthDom_expMeasure_two_one :
    ¬ ExcessWealthDom (expMeasure 2) (expMeasure 1) := by
  intro hdom
  have hle := (excessWealthDom_iff _ _).mp hdom 0 ⟨le_rfl, zero_le_one⟩
  rw [excessWealth_expMeasure (r := 2) (by norm_num) ⟨le_rfl, zero_le_one⟩,
    excessWealth_expMeasure (r := 1) one_pos ⟨le_rfl, zero_le_one⟩] at hle
  norm_num at hle

/-- Unconditional joint-hypothesis witness for `prop_1_part2_indep_ass1HalfLine`,
`prop_1_part2_matchedPairs_ass1HalfLine`, `prop_3_part2_indep_ass1HalfLine`, and
`prop_3_part2_matchedPairs_ass1HalfLine` using `expMeasure 2` vs `expMeasure 1` on the product
`Measure.infinitePi` space with `n k = k + 1`, `m k = k + 1`. -/
theorem bootstrapPower_twoSample_witness_ass1HalfLine :
    let P : Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 2).prod
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
    let n : ℕ → ℕ := fun k ↦ k + 1
    let X : ∀ k, Fin (n k) → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun _ i ω ↦ ω.1 i.1
    let Y : ∀ k, Fin (n k) → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun _ j ω ↦ ω.2 j.1
    IsProbabilityMeasure P ∧
    SatisfiesAss1HalfLine (expMeasure 2) (fun x ↦ 2 * Real.exp (-2 * x)) ∧
    SatisfiesAss1HalfLine (expMeasure 1) (fun x ↦ Real.exp (-x)) ∧
    ¬ TttOrderDom (expMeasure 2) (expMeasure 1) ∧
    ¬ ExcessWealthDom (expMeasure 2) (expMeasure 1) ∧
    (∀ k i, Measurable (X k i)) ∧
    (∀ k i, P.map (X k i) = expMeasure 2) ∧
    (∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) ∧
    (∀ k j, Measurable (Y k j)) ∧
    (∀ k j, P.map (Y k j) = expMeasure 1) ∧
    (∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P) ∧
    (∀ (r : ℝ≥0∞), 1 ≤ r → ∀ (α : ℝ), 0 < α →
      Tendsto (fun k ↦ P.real {θ | bootstrapTttPValue r (indepBootLaw (n k) (n k))
        (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ P.real {θ | bootstrapTttPValue r (matchedPairsBootLaw (n k))
        (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ P.real {θ | bootstrapEwPValue r (indepBootLaw (n k) (n k))
        (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ P.real {θ | bootstrapEwPValue r (matchedPairsBootLaw (n k))
        (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1)) := by
  have hμ : SatisfiesAss1HalfLine (expMeasure 2) (fun x ↦ 2 * Real.exp (-2 * x)) :=
    satisfiesAss1HalfLine_expMeasure (by norm_num)
  have hν : SatisfiesAss1HalfLine (expMeasure 1) (fun x ↦ Real.exp (-x)) := by
    simpa only [one_mul, neg_mul] using satisfiesAss1HalfLine_expMeasure one_pos
  have := hμ.isProb
  have := hν.isProb
  obtain ⟨hP, hn_top, hrate, hn1, hX, hXmap, hXindep, hY, hYmap, hYindep⟩ :=
    infinitePi_prod_array_facts (expMeasure 2) (expMeasure 1)
  refine ⟨hP, hμ, hν, not_tttOrderDom_expMeasure_two_one,
    not_excessWealthDom_expMeasure_two_one, hX, hXmap, hXindep, hY, hYmap, hYindep,
    fun r hr α hα ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact prop_1_part2_indep_ass1HalfLine hμ hν not_tttOrderDom_expMeasure_two_one hr hα
      hrate hn1 hn1 hX hXmap hXindep hY hYmap hYindep
  · exact prop_1_part2_matchedPairs_ass1HalfLine hμ hν not_tttOrderDom_expMeasure_two_one hr hα
      hn_top hn1 hX hXmap hXindep hY hYmap hYindep
  · exact prop_3_part2_indep_ass1HalfLine hμ hν not_excessWealthDom_expMeasure_two_one hr hα
      hrate hn1 hn1 hX hXmap hXindep hY hYmap hYindep
  · exact prop_3_part2_matchedPairs_ass1HalfLine hμ hν not_excessWealthDom_expMeasure_two_one hr hα
      hn_top hn1 hX hXmap hXindep hY hYmap hYindep

/-! ### Global-`ℝ` two-sample witnesses (`weibullMeasure 2 1` vs `weibullMeasure 2 2`) -/

private lemma cdf_weibull_two {b : ℝ} (hb : 0 < b) (x : ℝ) :
    cdf (weibullMeasure 2 b) x = if x ≤ 0 then 0 else 1 - Real.exp (-(x / b) ^ 2) := by
  rw [cdf_weibullMeasure_eq (by norm_num) hb]
  simp only [Real.rpow_two]

private lemma weibullPDFReal_two_eq {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (if 0 ≤ x then weibullPDFReal 2 b x else 0) =
      (2 / b ^ 2) * max 0 x * Real.exp (-((max 0 x) / b) ^ 2) := by
  by_cases hx : 0 < x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h,
      weibullPDFReal_of_pos (by norm_num) hb hx, max_eq_right hx.le,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
    ring
  · have hxle : x ≤ 0 := not_lt.mp hx
    rw [max_eq_left hxle]
    split_ifs <;> simp [weibullPDFReal_of_nonpos hxle]

private lemma hasDerivAt_cdf_weibull_two {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (cdf (weibullMeasure 2 b)) (if 0 ≤ x then weibullPDFReal 2 b x else 0) x := by
  rw [show (cdf (weibullMeasure 2 b) : ℝ → ℝ) =
      fun y ↦ if y ≤ 0 then 0 else 1 - Real.exp (-(y / b) ^ 2) from
        funext (cdf_weibull_two hb),
    weibullPDFReal_two_eq hb]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_left hx.le]
    simpa using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y (hy : y < 0) ↦ by simp [hy.le])
  · rw [max_self, mul_zero, zero_mul, hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦
      Metric.eventually_nhds_iff.mpr ⟨c * b ^ 2, by positivity, fun y hy ↦ ?_⟩
    simp only [sub_zero, smul_zero, le_refl, ↓reduceIte, Real.norm_eq_abs]
    rw [Real.dist_eq, sub_zero] at hy
    by_cases hy0 : y ≤ 0
    · simp only [hy0, ↓reduceIte, abs_zero]
      exact mul_nonneg hc.le (abs_nonneg y)
    · have h1 : 0 ≤ 1 - Real.exp (-(y / b) ^ 2) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
      simp only [hy0, ↓reduceIte, abs_of_nonneg h1]
      have hle_sq : 1 - Real.exp (-(y / b) ^ 2) ≤ y ^ 2 / b ^ 2 := by
        have hexp := Real.add_one_le_exp (-(y / b) ^ 2)
        rw [div_pow] at hexp ⊢
        linarith
      have hy_bd : y ^ 2 / b ^ 2 ≤ c * |y| := by
        rw [← sq_abs y, sq, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hb)).mpr hy.le) (abs_nonneg y)
      exact hle_sq.trans hy_bd
  · rw [max_eq_right hx.le]
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-(y / b) ^ 2))
        ((2 / b ^ 2) * x * Real.exp (-(x / b) ^ 2)) x := by
      have hbase : HasDerivAt (fun y : ℝ ↦ y / b) (1 / b) x := by
        simpa using (hasDerivAt_id x).div_const b
      simpa using ((hbase.pow 2).neg.exp.const_sub 1).congr_deriv (by dsimp; ring)
    exact hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y (hy : 0 < y) ↦ by simp [not_le.mpr hy])

/-- Any shape-`2` Weibull distribution `weibullMeasure 2 b` (`0 < b`) satisfies the global-`ℝ`
Assumption 1 (`SatisfiesAss1Real`) with density `weibullPDFReal 2 b`. -/
theorem satisfiesAss1Real_weibull_two {b : ℝ} (hb : 0 < b) :
    SatisfiesAss1Real (weibullMeasure 2 b) (weibullPDFReal 2 b) where
  isProb := isProbabilityMeasure_weibullMeasure (by norm_num) hb
  support_nonneg := measure_mono_null Set.Iio_subset_Iic_self (weibullMeasure_Iic_zero 2 b)
  cdf_zero := by simp [cdf_weibull_two hb]
  eq_withDensity := by
    rw [weibullMeasure_def]
    congr 1
    funext x
    rw [weibullPDF_eq_ofReal]
    split_ifs with hx
    · rfl
    · rw [weibullPDFReal_of_nonpos (not_le.mp hx).le]
  contDiff_cdf := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_cdf_weibull_two hb x).differentiableAt, ?_⟩
    rw [show deriv (cdf (weibullMeasure 2 b)) =
        fun x ↦ (2 / b ^ 2) * max 0 x * Real.exp (-((max 0 x) / b) ^ 2) from
      funext fun x ↦ by rw [(hasDerivAt_cdf_weibull_two hb x).deriv, weibullPDFReal_two_eq hb]]
    fun_prop
  hasDerivAt_cdf := hasDerivAt_cdf_weibull_two hb
  pos_density := fun _ hx ↦ (weibullPDFReal_pos_iff (by norm_num) hb).mpr hx
  finite_moment_two_add := by
    refine ⟨1, one_pos, (integrable_pow_weibullMeasure 2 b 3).congr ?_⟩
    filter_upwards [ae_pos_weibullMeasure 2 b] with x hx
    norm_num [abs_of_pos hx, Real.rpow_natCast]

/-- `weibullMeasure 2 1` does not dominate `weibullMeasure 2 2` in the TTT order, since
`T_{W(2,2)}(1) = 2 * Γ(3/2) > Γ(3/2) = T_{W(2,1)}(1)`. -/
theorem not_tttOrderDom_weibull_two_one_two_two :
    ¬ TttOrderDom (weibullMeasure 2 1) (weibullMeasure 2 2) := by
  intro hdom
  have hle := (tttOrderDom_iff _ _).mp hdom 1 ⟨zero_le_one, le_rfl⟩
  rw [tttTransform_weibullMeasure_one (a := 2) (b := 1) (by norm_num) one_pos,
    tttTransform_weibullMeasure_one (a := 2) (b := 2) (by norm_num) (by norm_num)] at hle
  have hpos : 0 < Real.Gamma (1 + 1 / (2 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
  linarith

/-- `weibullMeasure 2 1` does not dominate `weibullMeasure 2 2` in the excess wealth order, since
`W_{W(2,2)}(0) = 2 * Γ(3/2) > Γ(3/2) = W_{W(2,1)}(0)`. -/
theorem not_excessWealthDom_weibull_two_one_two_two :
    ¬ ExcessWealthDom (weibullMeasure 2 1) (weibullMeasure 2 2) := by
  intro hdom
  have hle := (excessWealthDom_iff _ _).mp hdom 0 ⟨le_rfl, zero_le_one⟩
  rw [excessWealth_zero, excessWealth_zero,
    integral_id_weibullMeasure (by norm_num) one_pos,
    integral_id_weibullMeasure (by norm_num) (by norm_num)] at hle
  have hpos : 0 < Real.Gamma (1 + 1 / (2 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
  linarith

/-- Unconditional joint-hypothesis witness for `prop_1_part2_indep_ass1Real`,
`prop_1_part2_matchedPairs_ass1Real`, `prop_3_part2_indep_ass1Real`, and
`prop_3_part2_matchedPairs_ass1Real` using `weibullMeasure 2 1` vs `weibullMeasure 2 2` on the
product `Measure.infinitePi` space with `n k = k + 1`, `m k = k + 1`. -/
theorem bootstrapPower_twoSample_witness_ass1Real :
    let P : Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
      (Measure.infinitePi fun _ : ℕ ↦ weibullMeasure 2 1).prod
        (Measure.infinitePi fun _ : ℕ ↦ weibullMeasure 2 2)
    let n : ℕ → ℕ := fun k ↦ k + 1
    let X : ∀ k, Fin (n k) → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun _ i ω ↦ ω.1 i.1
    let Y : ∀ k, Fin (n k) → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun _ j ω ↦ ω.2 j.1
    IsProbabilityMeasure P ∧
    SatisfiesAss1Real (weibullMeasure 2 1) (weibullPDFReal 2 1) ∧
    SatisfiesAss1Real (weibullMeasure 2 2) (weibullPDFReal 2 2) ∧
    ¬ TttOrderDom (weibullMeasure 2 1) (weibullMeasure 2 2) ∧
    ¬ ExcessWealthDom (weibullMeasure 2 1) (weibullMeasure 2 2) ∧
    (∀ k i, Measurable (X k i)) ∧
    (∀ k i, P.map (X k i) = weibullMeasure 2 1) ∧
    (∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) ∧
    (∀ k j, Measurable (Y k j)) ∧
    (∀ k j, P.map (Y k j) = weibullMeasure 2 2) ∧
    (∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P) ∧
    (∀ (r : ℝ≥0∞), 1 ≤ r → ∀ (α : ℝ), 0 < α →
      Tendsto (fun k ↦ P.real {θ | bootstrapTttPValue r (indepBootLaw (n k) (n k))
        (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ P.real {θ | bootstrapTttPValue r (matchedPairsBootLaw (n k))
        (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ P.real {θ | bootstrapEwPValue r (indepBootLaw (n k) (n k))
        (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ P.real {θ | bootstrapEwPValue r (matchedPairsBootLaw (n k))
        (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1)) := by
  have hμ := satisfiesAss1Real_weibull_two (b := 1) one_pos
  have hν := satisfiesAss1Real_weibull_two (b := 2) (by norm_num)
  have := hμ.isProb
  have := hν.isProb
  obtain ⟨hP, hn_top, hrate, hn1, hX, hXmap, hXindep, hY, hYmap, hYindep⟩ :=
    infinitePi_prod_array_facts (weibullMeasure 2 1) (weibullMeasure 2 2)
  refine ⟨hP, hμ, hν, not_tttOrderDom_weibull_two_one_two_two,
    not_excessWealthDom_weibull_two_one_two_two, hX, hXmap, hXindep, hY, hYmap, hYindep,
    fun r hr α hα ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact prop_1_part2_indep_ass1Real hμ hν not_tttOrderDom_weibull_two_one_two_two hr hα
      hrate hn1 hn1 hX hXmap hXindep hY hYmap hYindep
  · exact prop_1_part2_matchedPairs_ass1Real hμ hν not_tttOrderDom_weibull_two_one_two_two hr hα
      hn_top hn1 hX hXmap hXindep hY hYmap hYindep
  · exact prop_3_part2_indep_ass1Real hμ hν not_excessWealthDom_weibull_two_one_two_two hr hα
      hrate hn1 hn1 hX hXmap hXindep hY hYmap hYindep
  · exact prop_3_part2_matchedPairs_ass1Real hμ hν not_excessWealthDom_weibull_two_one_two_two hr hα
      hn_top hn1 hX hXmap hXindep hY hYmap hYindep

/-! ### One-sample NBUE witnesses (`singhMaddalaMeasure 4 1 1` and `2 2 1`) -/

private lemma cdf_sm_four_one_one_on_Ici {x : ℝ} (hx : 0 ≤ x) :
    cdf (singhMaddalaMeasure 4 1 1) x = 1 - ((1 + x) ^ 4)⁻¹ := by
  rw [cdf_singhMaddalaMeasure_eq (by norm_num) one_pos one_pos x]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [ite_eq_right hx_pos.not_ge, div_one, Real.rpow_one,
      Real.rpow_neg (by linarith), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `singhMaddalaMeasure 4 1 1` with density `x ↦ 4 / (1 + x) ^ 5` satisfies Assumption 1 on
the half-line `[0, ∞)`. Note that `4 / (1 + x) ^ 5` agrees with
`generalizedBetaPrimePDFReal 1 4 1 1 x` for all `x > 0` while taking the positive right-limit
value `4` at `x = 0` (since `generalizedBetaPrimePDFReal` vanishes at `0` by definition). -/
theorem satisfiesAss1HalfLine_singhMaddala_four_one_one :
    SatisfiesAss1HalfLine (singhMaddalaMeasure 4 1 1) (fun x ↦ 4 / (1 + x) ^ 5) where
  isProb := isProbabilityMeasure_singhMaddalaMeasure (by norm_num) one_pos one_pos
  support_nonneg := by
    rw [singhMaddalaMeasure_def]
    exact generalizedBetaPrimeMeasure_Iio_zero 1 4 1 1
  cdf_zero := by
    rw [cdf_singhMaddalaMeasure_eq (by norm_num) one_pos one_pos]
    simp
  eq_withDensity := by
    rw [singhMaddalaMeasure_def, generalizedBetaPrimeMeasure_eq_withDensity]
    refine withDensity_congr_ae ?_
    have hne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with x hx
    rw [generalizedBetaPrimePDF_eq_ofReal]
    rcases lt_or_gt_of_ne hx with hxlt | hxgt
    · rw [generalizedBetaPrimePDFReal_of_nonpos hxlt.le, ite_eq_right hxlt.not_ge]
    · rw [ite_eq_left hxgt.le,
        generalizedBetaPrimePDFReal_of_pos one_pos (by norm_num) one_pos one_pos hxgt,
        ProbabilityTheory.beta_one_left (by norm_num)]
      congr 1
      rw [div_one, show (1 : ℝ) * 1 - 1 = 0 by norm_num, Real.rpow_zero, Real.rpow_one,
        show (1 : ℝ) + 4 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
  contDiffOn_cdf := by
    have hsmooth : ContDiffOn ℝ 1 (fun x : ℝ ↦ 1 - ((1 + x) ^ 4)⁻¹) (Set.Ici 0) := by
      refine ContDiffOn.sub contDiffOn_const (ContDiffOn.inv ?_ fun x hx ↦ ?_)
      · exact (contDiffOn_const.add contDiffOn_id).pow 4
      · have hx0 : (0 : ℝ) ≤ x := hx
        positivity
    exact hsmooth.congr fun _ hx ↦ cdf_sm_four_one_one_on_Ici hx
  hasDerivWithinAt_cdf := fun x hx ↦ by
    have hx0 : (0 : ℝ) ≤ x := hx
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - ((1 + t) ^ 4)⁻¹) (4 / (1 + x) ^ 5) x := by
      have h1 := ((hasDerivAt_id x).const_add 1).fun_pow 4
      have hxpos : (0 : ℝ) < 1 + x := by linarith
      have h2 := (h1.inv (pow_ne_zero 4 (by simpa [id_eq] using hxpos.ne'))).const_sub (1 : ℝ)
      refine h2.congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat]
      field_simp [hxpos.ne']
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (cdf_sm_four_one_one_on_Ici hx0)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact cdf_sm_four_one_one_on_Ici hy
  continuousOn_density := by
    refine ContinuousOn.div continuousOn_const ?_ fun x hx ↦ ?_
    · exact (continuousOn_const.add continuousOn_id).pow 5
    · have hx0 : (0 : ℝ) ≤ x := hx
      positivity
  pos_density := fun _ hx ↦ by positivity
  finite_moment_two_add := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    have hint : Integrable (fun x : ℝ ↦ x ^ (5 / 2 : ℝ)) (singhMaddalaMeasure 4 1 1) := by
      rw [singhMaddalaMeasure_def,
        integrable_rpow_generalizedBetaPrimeMeasure_iff one_pos (by norm_num) one_pos one_pos]
      norm_num
    refine hint.congr ?_
    have hae : ∀ᵐ x ∂singhMaddalaMeasure 4 1 1, 0 < x := by
      rw [singhMaddalaMeasure_def]
      exact ae_mem_Ioi_generalizedBetaPrimeMeasure 1 4 1 1
    filter_upwards [hae] with x hx
    rw [abs_of_pos hx]
    norm_num

/-- Unconditional joint-hypothesis witness for `prop_2_part2_ass1HalfLine` and
`prop_2_part2_centered_ass1HalfLine` using `singhMaddalaMeasure 4 1 1` on
`Measure.infinitePi fun _ : ℕ ↦ singhMaddalaMeasure 4 1 1` with `n k = k + 1`. -/
theorem bootstrapPower_nbue_witness_ass1HalfLine :
    let μ : Measure ℝ := singhMaddalaMeasure 4 1 1
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    let n : ℕ → ℕ := fun k ↦ k + 1
    let X : ∀ k, Fin (n k) → (ℕ → ℝ) → ℝ := fun _ i ω ↦ ω i.1
    IsProbabilityMeasure P ∧
    SatisfiesAss1HalfLine μ (fun x ↦ 4 / (1 + x) ^ 5) ∧
    ¬ IsNBUE μ ∧
    (∀ k i, Measurable (X k i)) ∧
    (∀ k i, P.map (X k i) = μ) ∧
    (∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) ∧
    (∀ (r : ℝ≥0∞), 1 ≤ r → ∀ (α : ℝ), 0 < α →
      Tendsto (fun k ↦ P.real {θ | bootstrapNbuePValue r
        (uniformOn (Set.univ : Set (Fin (n k) → Fin (n k)))) (fun i ↦ X k i θ) < α})
        atTop (𝓝 1) ∧
      Tendsto (fun k ↦ P.real {θ |
        (uniformOn (Set.univ : Set (Fin (n k) → Fin (n k)))).real {ω |
          Real.sqrt (n k : ℝ) * phiFunctional r (⟨Subtype.val, continuous_subtype_val⟩ -
              empScaledTtt (fun i ↦ X k i θ)) <
            Real.sqrt (n k : ℝ) * phiFunctional r (empScaledTtt (fun i ↦ X k (ω i) θ) -
              empScaledTtt (fun i ↦ X k i θ))} < α})
        atTop (𝓝 1)) := by
  have hμ := satisfiesAss1HalfLine_singhMaddala_four_one_one
  have hnbue : ¬ IsNBUE (singhMaddalaMeasure 4 1 1) :=
    not_isNBUE_singhMaddalaMeasure (by norm_num) one_pos one_pos (by norm_num)
  have := hμ.isProb
  obtain ⟨hP, hn_top, hn1, hX, hXmap, hXindep⟩ :=
    infinitePi_array_facts (singhMaddalaMeasure 4 1 1)
  refine ⟨hP, hμ, hnbue, hX, hXmap, hXindep, fun r hr α hα ↦ ⟨?_, ?_⟩⟩
  · exact prop_2_part2_ass1HalfLine hμ hnbue hr hα hn_top hn1 hX hXmap hXindep
  · exact prop_2_part2_centered_ass1HalfLine hμ hnbue hr hα hn_top hn1 hX hXmap hXindep

private lemma cdf_sm_two_two_one (x : ℝ) :
    cdf (singhMaddalaMeasure 2 2 1) x =
      if x ≤ 0 then 0 else 1 - ((1 + x ^ 2) ^ 2)⁻¹ := by
  rw [cdf_singhMaddalaMeasure_eq (by norm_num) (by norm_num) one_pos x]
  split_ifs with hx
  · rfl
  · rw [div_one, Real.rpow_two, Real.rpow_neg (by positivity),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma gb2Pdf_two_two_one_eq (x : ℝ) :
    (if 0 ≤ x then generalizedBetaPrimePDFReal 1 2 2 1 x else 0) =
      4 * max 0 x / (1 + (max 0 x) ^ 2) ^ 3 := by
  by_cases hx : 0 < x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h,
      generalizedBetaPrimePDFReal_of_pos one_pos (by norm_num) (by norm_num) one_pos hx,
      max_eq_right hx.le, ProbabilityTheory.beta_one_left (by norm_num), div_one,
      show (1 : ℝ) * 2 - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
      show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  · have hxle : x ≤ 0 := not_lt.mp hx
    rw [max_eq_left hxle]
    split_ifs <;> simp [generalizedBetaPrimePDFReal_of_nonpos hxle]

private lemma hasDerivAt_cdf_sm_two_two_one (x : ℝ) :
    HasDerivAt (cdf (singhMaddalaMeasure 2 2 1))
      (if 0 ≤ x then generalizedBetaPrimePDFReal 1 2 2 1 x else 0) x := by
  rw [show (cdf (singhMaddalaMeasure 2 2 1) : ℝ → ℝ) =
      fun y ↦ if y ≤ 0 then 0 else 1 - ((1 + y ^ 2) ^ 2)⁻¹ from funext cdf_sm_two_two_one,
    gb2Pdf_two_two_one_eq]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_left hx.le]
    simpa using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y (hy : y < 0) ↦ by simp [hy.le])
  · rw [max_self, mul_zero, zero_div, hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦
      Metric.eventually_nhds_iff.mpr ⟨c / 2, half_pos hc, fun y hy ↦ ?_⟩
    simp only [sub_zero, smul_zero, le_refl, ↓reduceIte, Real.norm_eq_abs]
    rw [Real.dist_eq, sub_zero] at hy
    by_cases hy0 : y ≤ 0
    · simp only [hy0, ↓reduceIte, abs_zero]
      exact mul_nonneg hc.le (abs_nonneg y)
    · have hden : (0 : ℝ) < (1 + y ^ 2) ^ 2 := by positivity
      have h1 : 0 ≤ 1 - ((1 + y ^ 2) ^ 2)⁻¹ := by
        rw [sub_nonneg]
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y])
      simp only [hy0, ↓reduceIte, abs_of_nonneg h1]
      have hsub : 1 - ((1 + y ^ 2) ^ 2)⁻¹ ≤ 2 * y ^ 2 := by
        rw [inv_eq_one_div, one_sub_div hden.ne', div_le_iff₀ hden]
        nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
      have hy_bd : 2 * y ^ 2 ≤ c * |y| := by
        rw [← sq_abs y, sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg y)
      exact hsub.trans hy_bd
  · rw [max_eq_right hx.le]
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - ((1 + y ^ 2) ^ 2)⁻¹) (4 * x / (1 + x ^ 2) ^ 3) x := by
      have h1 := ((hasDerivAt_pow 2 x).const_add 1).fun_pow 2
      have h2 := (h1.inv (by positivity)).const_sub (1 : ℝ)
      refine h2.congr_deriv ?_
      have hxden : (0 : ℝ) < 1 + x ^ 2 := by positivity
      field_simp [hxden.ne']
      ring
    exact hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y (hy : 0 < y) ↦ by simp [not_le.mpr hy])

/-- `singhMaddalaMeasure 2 2 1` satisfies the global-`ℝ` Assumption 1 (`SatisfiesAss1Real`) with
density `generalizedBetaPrimePDFReal 1 2 2 1`. -/
theorem satisfiesAss1Real_singhMaddala_two_two_one :
    SatisfiesAss1Real (singhMaddalaMeasure 2 2 1) (generalizedBetaPrimePDFReal 1 2 2 1) where
  isProb := isProbabilityMeasure_singhMaddalaMeasure (by norm_num) (by norm_num) one_pos
  support_nonneg := by
    rw [singhMaddalaMeasure_def]
    exact generalizedBetaPrimeMeasure_Iio_zero 1 2 2 1
  cdf_zero := by
    rw [cdf_singhMaddalaMeasure_eq (by norm_num) (by norm_num) one_pos]
    simp
  eq_withDensity := by
    rw [singhMaddalaMeasure_def, generalizedBetaPrimeMeasure_eq_withDensity]
    congr 1
    funext x
    rw [generalizedBetaPrimePDF_eq_ofReal]
    split_ifs with hx
    · rfl
    · rw [generalizedBetaPrimePDFReal_of_nonpos (not_le.mp hx).le]
  contDiff_cdf := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_cdf_sm_two_two_one x).differentiableAt, ?_⟩
    rw [show deriv (cdf (singhMaddalaMeasure 2 2 1)) =
        fun x ↦ 4 * max 0 x / (1 + (max 0 x) ^ 2) ^ 3 from
      funext fun x ↦ by rw [(hasDerivAt_cdf_sm_two_two_one x).deriv, gb2Pdf_two_two_one_eq]]
    refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_
    positivity
  hasDerivAt_cdf := hasDerivAt_cdf_sm_two_two_one
  pos_density := fun x hx ↦ by
    rw [generalizedBetaPrimePDFReal_of_pos one_pos (by norm_num) (by norm_num) one_pos hx,
      ProbabilityTheory.beta_one_left (by norm_num), div_one,
      show (1 : ℝ) * 2 - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
      show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    positivity
  finite_moment_two_add := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    have hint : Integrable (fun x : ℝ ↦ x ^ (5 / 2 : ℝ)) (singhMaddalaMeasure 2 2 1) := by
      rw [singhMaddalaMeasure_def,
        integrable_rpow_generalizedBetaPrimeMeasure_iff one_pos (by norm_num) (by norm_num)
          one_pos]
      norm_num
    refine hint.congr ?_
    have hae : ∀ᵐ x ∂singhMaddalaMeasure 2 2 1, 0 < x := by
      rw [singhMaddalaMeasure_def]
      exact ae_mem_Ioi_generalizedBetaPrimeMeasure 1 2 2 1
    filter_upwards [hae] with x hx
    rw [abs_of_pos hx]
    norm_num

/-- Unconditional joint-hypothesis witness for `prop_2_part2_ass1Real` and
`prop_2_part2_centered_ass1Real` using `singhMaddalaMeasure 2 2 1` on
`Measure.infinitePi fun _ : ℕ ↦ singhMaddalaMeasure 2 2 1` with `n k = k + 1`. -/
theorem bootstrapPower_nbue_witness_ass1Real :
    let μ : Measure ℝ := singhMaddalaMeasure 2 2 1
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    let n : ℕ → ℕ := fun k ↦ k + 1
    let X : ∀ k, Fin (n k) → (ℕ → ℝ) → ℝ := fun _ i ω ↦ ω i.1
    IsProbabilityMeasure P ∧
    SatisfiesAss1Real μ (generalizedBetaPrimePDFReal 1 2 2 1) ∧
    ¬ IsNBUE μ ∧
    (∀ k i, Measurable (X k i)) ∧
    (∀ k i, P.map (X k i) = μ) ∧
    (∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) ∧
    (∀ (r : ℝ≥0∞), 1 ≤ r → ∀ (α : ℝ), 0 < α →
      Tendsto (fun k ↦ P.real {θ | bootstrapNbuePValue r
        (uniformOn (Set.univ : Set (Fin (n k) → Fin (n k)))) (fun i ↦ X k i θ) < α})
        atTop (𝓝 1) ∧
      Tendsto (fun k ↦ P.real {θ |
        (uniformOn (Set.univ : Set (Fin (n k) → Fin (n k)))).real {ω |
          Real.sqrt (n k : ℝ) * phiFunctional r (⟨Subtype.val, continuous_subtype_val⟩ -
              empScaledTtt (fun i ↦ X k i θ)) <
            Real.sqrt (n k : ℝ) * phiFunctional r (empScaledTtt (fun i ↦ X k (ω i) θ) -
              empScaledTtt (fun i ↦ X k i θ))} < α})
        atTop (𝓝 1)) := by
  have hμ := satisfiesAss1Real_singhMaddala_two_two_one
  have hnbue : ¬ IsNBUE (singhMaddalaMeasure 2 2 1) :=
    not_isNBUE_singhMaddalaMeasure (by norm_num) (by norm_num) one_pos (by norm_num)
  have := hμ.isProb
  obtain ⟨hP, hn_top, hn1, hX, hXmap, hXindep⟩ :=
    infinitePi_array_facts (singhMaddalaMeasure 2 2 1)
  refine ⟨hP, hμ, hnbue, hX, hXmap, hXindep, fun r hr α hα ↦ ⟨?_, ?_⟩⟩
  · exact prop_2_part2_ass1Real hμ hnbue hr hα hn_top hn1 hX hXmap hXindep
  · exact prop_2_part2_centered_ass1Real hμ hnbue hr hα hn_top hn1 hX hXmap hXindep

end Papers.arxiv_2310_13339
