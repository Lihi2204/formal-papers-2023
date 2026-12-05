module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Manrique-Mirón, "Condition Number of
   Random Tridiagonal Toeplitz Matrix", arXiv:2305.11971, https://arxiv.org/abs/2305.11971.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2305_11971.AffineIntervalExtrema
public import Papers.arxiv_2305_11971.MainTheorem
public import Papers.arxiv_2305_11971.TridiagonalToeplitz
public import TauCeti.Probability.Distributions.Cauchy.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CDF

/-!
# Worked Symmetric Distributional Examples (Rademacher and Standard Cauchy)

Formalizes Section 4 (`sec:Examples`, items 1–2) of Paulo Manrique-Mirón, *"Condition Number of
Random Tridiagonal Toeplitz Matrix"* (`arXiv:2305.11971`), covering Rademacher and Standard Cauchy
entries in the symmetric tridiagonal Toeplitz model, together with a counterexample showing that the
naive product ratio integral in eq. (248) assigns strictly positive mass to `{V / W ≤ 1}`.
(Symmetric Standard Normal Example 3 and non-symmetric Examples 4–5 appear in `ExamplesSymm.lean`
and `ExamplesNonSymm.lean`.)

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2305_11971

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal Real

public section

noncomputable section

/-! ### 1. Shared Probability, Calculus, and Affine Helpers -/

/-- A set holding almost surely under a probability measure has `P.real` equal to `1`. -/
private lemma probReal_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hae : ∀ᵐ ω ∂P, ω ∈ s) : P.real s = 1 := by
  have hs : s =ᵐ[P] Set.univ := ae_eq_univ.mpr (ae_iff.mp hae)
  rw [measureReal_congr hs, probReal_univ]

/-- Disintegration of `P((X, Y) ∈ E)` for independent `X, Y` with laws `μ, ν`. -/
lemma prob_pair_eq_integral_snd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXY : IndepFun X Y P) (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    P.real {ω | (X ω, Y ω) ∈ E} = ∫ y, μ.real {x | (x, y) ∈ E} ∂ν := by
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod ν) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hXY
  rw [hprod.measureReal_eq (p := fun p ↦ p ∈ E) hE, Set.ofPred_mem_eq, measureReal_def,
    Measure.prod_apply_symm hE]
  have hmeas : Measurable (fun y : ℝ ↦ μ.real ((fun x ↦ (x, y)) ⁻¹' E)) :=
    (measurable_measure_prodMk_right hE).ennreal_toReal
  have hint_eq : ∫ y, μ.real {x | (x, y) ∈ E} ∂ν =
      (∫⁻ y, ENNReal.ofReal (μ.real {x | (x, y) ∈ E}) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hmeas.aestronglyMeasurable
  rw [hint_eq]
  congr 1
  refine lintegral_congr fun y ↦ ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rfl

/-- Symmetry reduction `∫ f = 2 * ∫_{y > 0} f` for even integrable functions on `ℝ`. -/
lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ y, f (-y) = f y) :
    ∫ y, f y = 2 * ∫ y in Set.Ioi (0 : ℝ), f y := by
  have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hf
  rw [Set.compl_Iic] at hsplit
  have hneg : ∫ y in Set.Iic (0 : ℝ), f y = ∫ y in Set.Ioi (0 : ℝ), f y := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding f (Set.Iic (0 : ℝ))
    have hpre : Neg.neg ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by ext y; simp
    rw [hpre, integral_Ici_eq_integral_Ioi] at hcomp
    simpa [heven] using hcomp.symm
  linarith

private lemma hasDerivAt_arctan_add (b u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.arctan (x + b)) (1 / (1 + (u + b) ^ 2)) u := by
  have h := (Real.hasDerivAt_arctan (u + b)).comp u ((hasDerivAt_id u).add_const b)
  simpa [Function.comp_def] using h

private lemma integral_Ioc_inv_one_add_sq_add (b w : ℝ) :
    ∫ u in (0 : ℝ)..w, 1 / (1 + (u + b) ^ 2) = Real.arctan (w + b) - Real.arctan b := by
  have hcont : Continuous (fun u : ℝ ↦ 1 / (1 + (u + b) ^ 2)) :=
    Continuous.div continuous_const (by fun_prop) (fun u ↦ by dsimp; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hasDerivAt_arctan_add b u)
    (hcont.intervalIntegrable 0 w), zero_add]

/-- Strict positivity of an integral over `(0, ∞)` for a nonnegative integrable function that
is continuous and strictly positive at some point `x₀ > 0`. -/
lemma integral_pos_of_continuousOn_Ioi {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi (0 : ℝ)))
    (hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x)
    (hint : IntegrableOn f (Set.Ioi (0 : ℝ)))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioi (0 : ℝ)) (hpos : 0 < f x₀) :
    0 < ∫ x in Set.Ioi (0 : ℝ), f x := by
  have hnhds : ∀ᶠ x in nhdsWithin x₀ (Set.Ioi (0 : ℝ)), f x₀ / 2 < f x :=
    (hcont x₀ hx₀).eventually (lt_mem_nhds (half_lt_self hpos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
  obtain ⟨ε, hε, hball⟩ := hnhds
  let δ := min (ε / 2) (x₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hx₀)
  have hsub : Set.Ioc (x₀ - δ) (x₀ + δ) ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx; simp only [Set.mem_Ioc, Set.mem_Ioi] at hx ⊢
    have : δ ≤ x₀ / 2 := min_le_right _ _
    linarith [hx₀.out]
  have hge : ∀ x ∈ Set.Ioc (x₀ - δ) (x₀ + δ), f x₀ / 2 ≤ f x := by
    intro x hx
    have hdist : dist x x₀ < ε := by
      rw [Real.dist_eq, abs_lt]
      have : δ ≤ ε / 2 := min_le_left _ _
      simp only [Set.mem_Ioc] at hx; constructor <;> linarith
    exact (hball hdist (hsub hx)).le
  have h1 : (f x₀ / 2) * volume.real (Set.Ioc (x₀ - δ) (x₀ + δ)) ≤
      ∫ x in Set.Ioc (x₀ - δ) (x₀ + δ), f x :=
    setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne hge
      (hint.mono_set hsub)
  have h2 : ∫ x in Set.Ioc (x₀ - δ) (x₀ + δ), f x ≤ ∫ x in Set.Ioi (0 : ℝ), f x :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg)
      (Filter.Eventually.of_forall fun x hx ↦ hsub hx)
  have hvol : 0 < volume.real (Set.Ioc (x₀ - δ) (x₀ + δ)) := by
    rw [Real.volume_real_Ioc_of_le (by linarith)]; linarith
  have hprod : 0 < (f x₀ / 2) * volume.real (Set.Ioc (x₀ - δ) (x₀ + δ)) :=
    mul_pos (half_pos hpos) hvol
  linarith

/-- Characterization of `affineAbsMax x b ≤ y` for `b ≥ 0`. -/
lemma affineAbsMax_le_iff {x b y : ℝ} (hb : 0 ≤ b) :
    affineAbsMax x b ≤ y ↔ b ≤ y ∧ x ∈ Set.Icc (-(y - b)) (y - b) := by
  simp only [affineAbsMax_apply, max_le_iff, abs_le, Set.mem_Icc]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨hby, hlo, hhi⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- Characterization of `affineIntervalMin x b = 0` for `b > 0`. -/
lemma affineIntervalMin_eq_zero_iff_Icc {x b : ℝ} (hb : 0 < b) :
    affineIntervalMin x b = 0 ↔ x ∈ Set.Icc (-b) b := by
  by_cases hroot : affineRootInUnit x b
  · rw [affineIntervalMin_of_root hroot]
    rcases (affineRootInUnit_iff x b).mp hroot with ⟨_, hlo, hhi⟩
    rw [le_div_iff₀ hb] at hlo; rw [div_le_iff₀ hb] at hhi
    have hmem : x ∈ Set.Icc (-b) b := ⟨by linarith, by linarith⟩
    simp [hmem]
  · rw [affineIntervalMin_of_not_root hroot]
    have hnot : x ∉ Set.Icc (-b) b := fun ⟨hlo, hhi⟩ ↦
      hroot ((affineRootInUnit_iff x b).mpr ⟨hb.ne', (le_div_iff₀ hb).mpr (by linarith),
        (div_le_iff₀ hb).mpr (by linarith)⟩)
    have hpos : 0 < affineAbsMin x b := by
      rw [affineAbsMin_apply, lt_min_iff]; simp only [abs_pos, sub_ne_zero]
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with hlt | hgt <;> exact ⟨by linarith, by linarith⟩
    simp only [hpos.ne', hnot]

/-- Characterization of `0 < affineIntervalMin x b ≤ w` for `b > 0`. -/
lemma affineIntervalMin_pos_le_iff {x b w : ℝ} (hb : 0 < b) :
    0 < affineIntervalMin x b ∧ affineIntervalMin x b ≤ w ↔
      x ∈ Set.Ico (-(b + w)) (-b) ∪ Set.Ioc b (b + w) := by
  by_cases hroot : affineRootInUnit x b
  · rw [affineIntervalMin_of_root hroot]
    have hmem : x ∈ Set.Icc (-b) b :=
      (affineIntervalMin_eq_zero_iff_Icc hb).mp (affineIntervalMin_of_root hroot)
    simp only [lt_irrefl, false_and, false_iff, Set.mem_union, Set.mem_Ico, Set.mem_Ioc,
      not_or, not_and_or, not_lt, not_le]
    exact ⟨Or.inr hmem.1, Or.inl hmem.2⟩
  · rw [affineIntervalMin_of_not_root hroot]
    have hnot : x ∉ Set.Icc (-b) b := fun hmem ↦ hroot ((affineRootInUnit_iff x b).mpr
      ⟨hb.ne', (le_div_iff₀ hb).mpr (by linarith [hmem.2]),
        (div_le_iff₀ hb).mpr (by linarith [hmem.1])⟩)
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    simp only [affineAbsMin_apply, lt_min_iff, min_le_iff, abs_pos, abs_le, Set.mem_union,
      Set.mem_Ico, Set.mem_Ioc]
    rcases hnot with hlt | hgt
    · have habs1 : |x - b| = -(x - b) := abs_of_neg (by linarith)
      have habs2 : |x + b| = -(x + b) := abs_of_neg (by linarith)
      refine ⟨fun ⟨_, hle⟩ ↦ Or.inl ?_, fun h ↦ ?_⟩
      · rcases hle with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith, hlt⟩
      · rcases h with ⟨_, _⟩ | ⟨_, _⟩
        · exact ⟨⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩⟩
        · linarith
    · have habs1 : |x - b| = x - b := abs_of_pos (by linarith)
      have habs2 : |x + b| = x + b := abs_of_pos (by linarith)
      refine ⟨fun ⟨_, hle⟩ ↦ Or.inr ?_, fun h ↦ ?_⟩
      · rcases hle with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨hgt, by linarith⟩
      · rcases h with ⟨_, _⟩ | ⟨_, _⟩
        · linarith
        · exact ⟨⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩

/-- Measurability of `{(x, y) | symmLimitMax x y ≤ z}`. -/
lemma measurableSet_symmLimitMax_le (z : ℝ) :
    MeasurableSet {p : ℝ × ℝ | symmLimitMax p.1 p.2 ≤ z} :=
  measurableSet_Iic.preimage (measurable_symmLimitMax measurable_fst measurable_snd)

/-- Measurability of `{(x, y) | symmLimitMin x y = 0}`. -/
lemma measurableSet_symmLimitMin_eq_zero :
    MeasurableSet {p : ℝ × ℝ | symmLimitMin p.1 p.2 = 0} :=
  (measurableSet_singleton 0).preimage (measurable_symmLimitMin measurable_fst measurable_snd)

/-- Measurability of `{(x, y) | 0 < symmLimitMin x y ≤ w}`. -/
lemma measurableSet_symmLimitMin_pos_le (w : ℝ) :
    MeasurableSet {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧ symmLimitMin p.1 p.2 ≤ w} :=
  (measurableSet_Ioi.preimage (measurable_symmLimitMin measurable_fst measurable_snd)).inter
    (measurableSet_Iic.preimage (measurable_symmLimitMin measurable_fst measurable_snd))

/-- If `W > 0` and `V / W ≤ 1` in the symmetric model, then necessarily `Y = 0`. -/
lemma symm_ratio_le_one_subset_snd_eq_zero {Ω : Type*} (X Y : Ω → ℝ) :
    {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
      symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ 1} ⊆ {ω | Y ω = 0} := by
  intro ω ⟨hpos, hle⟩
  rw [div_le_one hpos] at hle
  have heq : symmLimitMin (X ω) (Y ω) = symmLimitMax (X ω) (Y ω) :=
    le_antisymm (symmLimitMin_le_symmLimitMax (X ω) (Y ω)) hle
  by_contra hy0
  have hy_ne : Y ω ≠ 0 := hy0
  have hbpos : 0 < 2 * |Y ω| := by positivity
  by_cases hr : affineRootInUnit (X ω) (2 * |Y ω|)
  · rw [symmLimitMin_apply, affineIntervalMin_of_root hr] at hpos; exact lt_irrefl 0 hpos
  · rw [symmLimitMin_apply, affineIntervalMin_of_not_root hr, affineAbsMin_apply] at heq
    rw [symmLimitMax_apply, affineAbsMax_apply] at heq
    set a := X ω; set b := 2 * |Y ω|
    have h1 : |a - b| ≤ max |a - b| |a + b| := le_max_left _ _
    have h2 : |a + b| ≤ max |a - b| |a + b| := le_max_right _ _
    rw [← heq] at h1 h2
    have hsame : |a - b| = |a + b| :=
      le_antisymm (le_trans h1 (min_le_right _ _)) (le_trans h2 (min_le_left _ _))
    rcases abs_eq_abs.mp hsame with h | h
    · linarith
    · have hx0 : a = 0 := by linarith
      exact hr ((affineRootInUnit_iff _ _).mpr ⟨hbpos.ne', by simp [hx0]⟩)

/-! ### 2. Example 1: Symmetric Rademacher Entries -/

private lemma rademacher_symm_pointwise {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    affineAbsMin x (2 * |y|) = 1 ∧ symmLimitMax x y = 3 ∧ symmLimitMin x y = 0 := by
  have hy_abs : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
  simp only [symmLimitMax_apply, symmLimitMin_apply, hy_abs, mul_one]
  rcases hx with rfl | rfl
  · exact ⟨by simp [affineAbsMin_apply]; norm_num, by simp [affineAbsMax_apply]; norm_num,
      affineIntervalMin_of_root ((affineRootInUnit_iff _ _).mpr ⟨by norm_num, by norm_num⟩)⟩
  · exact ⟨by simp [affineAbsMin_apply]; norm_num, by simp [affineAbsMax_apply]; norm_num,
      affineIntervalMin_of_root ((affineRootInUnit_iff _ _).mpr ⟨by norm_num, by norm_num⟩)⟩

/-- **Example 1a (`sec:Examples`, item 1)**: For Rademacher variables `X, Y`, the endpoint extrema
and interval minimum satisfy `m = 1`, `M = 3`, and `W = 0` almost surely. -/
theorem ex1_rademacher_symm_extrema_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ}
    (hX : HasLaw X rademacherMeasure P) (hY : HasLaw Y rademacherMeasure P) :
    ∀ᵐ ω ∂P,
      affineAbsMin (X ω) (2 * |Y ω|) = 1 ∧
      symmLimitMax (X ω) (Y ω) = 3 ∧
      symmLimitMin (X ω) (Y ω) = 0 := by
  filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hX.map_eq,
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hY.map_eq] with ω hx hy
  exact rademacher_symm_pointwise hx hy

/-- **Example 1b (`sec:Examples`, item 1)**: In the symmetric Rademacher case, `P(W = 0) = 1`. -/
theorem ex1_rademacher_symm_prob_min_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : HasLaw X rademacherMeasure P) (hY : HasLaw Y rademacherMeasure P) :
    P.real {ω | symmLimitMin (X ω) (Y ω) = 0} = 1 :=
  probReal_eq_one_of_ae ((ex1_rademacher_symm_extrema_ae hX hY).mono fun _ h ↦ h.2.2)

private lemma rademacher_symm_singular_iff_dvd {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    minSingularValue (symmTridiagToeplitz n (x : ℂ) (y : ℂ)) = 0 ↔ 3 ∣ n + 1 := by
  have hy_abs : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hn0 : 0 < n := by omega
  rw [minSingularValue_symmTridiagToeplitz hn0 x y]
  have hinf : Finset.univ.inf' ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
      (fun j : Fin n ↦ symmTridiagSingularValue n x y j) = 0 ↔
      ∃ j : Fin n, symmTridiagSingularValue n x y j = 0 := by
    refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ le_antisymm
      (hj ▸ Finset.inf'_le _ (Finset.mem_univ j))
      (Finset.le_inf' _ _ fun k _ ↦ abs_nonneg _)⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
      (fun j : Fin n ↦ symmTridiagSingularValue n x y j)
    exact ⟨j, hj.symm.trans h⟩
  rw [hinf]
  simp only [symmTridiagSingularValue_def, hy_abs, mul_one, abs_eq_zero]
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  constructor
  · rintro ⟨j, hj⟩
    have hj_pos : (0 : ℝ) < Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ) := by positivity
    have hj_lt : Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hn1]
      have : (j.val : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
      nlinarith [Real.pi_pos]
    rcases hx with rfl | rfl
    · have hcos2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]; ring
      have hcos : Real.cos (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ)) =
          Real.cos (2 * Real.pi / 3) := by rw [hcos2]; linarith
      have harg := Real.injOn_cos ⟨hj_pos.le, hj_lt.le⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos
      have hmul : 3 * ((j.val : ℝ) + 1) = 2 * ((n : ℝ) + 1) := by
        have h1 := congrArg (· * (3 * ((n : ℝ) + 1))) harg
        field_simp [Real.pi_ne_zero, hn1.ne'] at h1; linarith
      have hnat : 3 * (j.val + 1) = 2 * (n + 1) := by exact_mod_cast hmul
      omega
    · have hcos : Real.cos (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ)) =
          Real.cos (Real.pi / 3) := by rw [Real.cos_pi_div_three]; linarith
      have harg := Real.injOn_cos ⟨hj_pos.le, hj_lt.le⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos
      have hmul : 3 * ((j.val : ℝ) + 1) = (n : ℝ) + 1 := by
        have h1 := congrArg (· * (3 * ((n : ℝ) + 1))) harg
        field_simp [Real.pi_ne_zero, hn1.ne'] at h1; linarith
      have hnat : 3 * (j.val + 1) = n + 1 := by exact_mod_cast hmul
      omega
  · rintro ⟨k, hk⟩
    have hk1 : 1 ≤ k := by omega
    rcases hx with rfl | rfl
    · refine ⟨⟨2 * k - 1, by omega⟩, ?_⟩
      have hcast : (((2 * k - 1 : ℕ) : ℝ) + 1) = 2 * (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; push_cast; ring
      have hn_cast : (n : ℝ) + 1 = 3 * (k : ℝ) := by exact_mod_cast hk
      rw [hcast, hn_cast]
      have harg : Real.pi * (2 * (k : ℝ)) / (3 * (k : ℝ)) = 2 * Real.pi / 3 := by
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp [hk0]
      rw [harg, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    · refine ⟨⟨k - 1, by omega⟩, ?_⟩
      have hcast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
        rw [Nat.cast_sub hk1, Nat.cast_one]; ring
      have hn_cast : (n : ℝ) + 1 = 3 * (k : ℝ) := by exact_mod_cast hk
      rw [hcast, hn_cast]
      have harg : Real.pi * (k : ℝ) / (3 * (k : ℝ)) = Real.pi / 3 := by
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp [hk0]
      rw [harg, Real.cos_pi_div_three]; norm_num

/-- **Example 1c (`sec:Examples`, item 1)**: For finite `n ≥ 1`, a symmetric Rademacher
tridiagonal Toeplitz matrix is singular with probability `1` when `3 ∣ n + 1` and `0` otherwise. -/
theorem ex1_rademacher_symm_finite_n_singular_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : HasLaw X rademacherMeasure P) (hY : HasLaw Y rademacherMeasure P)
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) = 0} =
      if 3 ∣ n + 1 then 1 else 0 := by
  have hae_xy :=
    (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hX.map_eq).and
      (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hY.map_eq)
  split_ifs with hdvd
  · refine probReal_eq_one_of_ae ?_
    filter_upwards [hae_xy] with ω ⟨hx, hy⟩
    exact (rademacher_symm_singular_iff_dvd hn hx hy).mpr hdvd
  · rw [measureReal_eq_zero_iff]
    have hsub : {ω | minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) = 0} ⊆
        {ω | ¬((X ω = 1 ∨ X ω = -1) ∧ (Y ω = 1 ∨ Y ω = -1))} := fun ω heq hxy ↦
      hdvd ((rademacher_symm_singular_iff_dvd hn hxy.1 hxy.2).mp heq)
    exact measure_mono_null hsub (ae_iff.mp hae_xy)

/-- **Example 1d (`sec:Examples`, item 1)**: For every `ε > 0`, the probability that
`σ_min(T_n^{(3)}) ≤ ε` converges to `1` as `n → ∞`. -/
theorem ex1_rademacher_symm_tendsto_singular {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : HasLaw X rademacherMeasure P) (hY : HasLaw Y rademacherMeasure P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω |
      minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ ε}) atTop (nhds 1) := by
  have ht1 : ∀ᶠ n in atTop, affineChebyshevMin n 1 2 < ε :=
    (tendsto_affineChebyshevMin 1 2).eventually (gt_mem_nhds (by
      have h0 : affineIntervalMin 1 2 = 0 :=
        affineIntervalMin_of_root ((affineRootInUnit_iff _ _).mpr ⟨by norm_num, by norm_num⟩)
      linarith))
  have htm1 : ∀ᶠ n in atTop, affineChebyshevMin n (-1) 2 < ε :=
    (tendsto_affineChebyshevMin (-1) 2).eventually (gt_mem_nhds (by
      have h0 : affineIntervalMin (-1) 2 = 0 :=
        affineIntervalMin_of_root ((affineRootInUnit_iff _ _).mpr ⟨by norm_num, by norm_num⟩)
      linarith))
  have hae_xy :=
    (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hX.map_eq).and
      (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hY.map_eq)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0, ht1, htm1] with n hn h1 hm1
  symm; refine probReal_eq_one_of_ae ?_
  filter_upwards [hae_xy] with ω ⟨hx, hy⟩
  have hy_abs : |Y ω| = 1 := by rcases hy with h | h <;> simp [h]
  rw [minSingularValue_symmTridiagToeplitz hn (X ω) (Y ω)]
  have hcheb : Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun j : Fin n ↦ symmTridiagSingularValue n (X ω) (Y ω) j) =
      affineChebyshevMin n (X ω) 2 := by
    rw [affineChebyshevMin_of_pos hn]; congr 1; ext j
    simp [symmTridiagSingularValue_def, hy_abs]
  rw [hcheb]
  rcases hx with hx1 | hxm1
  · rw [hx1]; exact h1.le
  · rw [hxm1]; exact hm1.le

/-! ### 3. Example 2: Symmetric Standard Cauchy Entries -/

private lemma cauchy01_real_interval (a c : ℝ) (hac : a ≤ c) :
    (cauchyMeasure 0 1).real (Set.Ioc a c) = (Real.arctan c - Real.arctan a) / Real.pi := by
  have h1 := cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero c
  have h2 := cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero a
  have hnull : NullSingletonClass (cauchyMeasure 0 1) := by
    rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]; infer_instance
  rw [cdf_eq_real] at h1 h2
  have hdiff := measureReal_sdiff (Set.Iic_subset_Iic.mpr hac) measurableSet_Iic
    (μ := cauchyMeasure 0 1)
  rw [Set.Iic_sdiff_Iic] at hdiff
  rw [hdiff, h1, h2]
  simp only [sub_zero, NNReal.coe_one, div_one]; ring

private lemma cauchy01_real_Icc_symm (a : ℝ) (ha : 0 ≤ a) :
    (cauchyMeasure 0 1).real (Set.Icc (-a) a) = (2 / Real.pi) * Real.arctan a := by
  have h0 : NullSingletonClass (cauchyMeasure 0 1) := by
    rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]; infer_instance
  have hae : (Set.Icc (-a) a : Set ℝ) =ᵐ[cauchyMeasure 0 1] Set.Ioc (-a) a := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (-a))
    simp only [Set.mem_Icc, Set.mem_Ioc, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hx ⊢
    by_contra hne
    exact hx ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
  rw [measureReal_congr hae, cauchy01_real_interval (-a) a (by linarith), Real.arctan_neg]; ring

private lemma cauchy01_real_Ico_neg_union_Ioc (b w : ℝ) (hb : 0 < b) (hw : 0 ≤ w) :
    (cauchyMeasure 0 1).real (Set.Ico (-(b + w)) (-b) ∪ Set.Ioc b (b + w)) =
      (2 / Real.pi) * (Real.arctan (b + w) - Real.arctan b) := by
  have hdisj : Disjoint (Set.Ico (-(b + w)) (-b)) (Set.Ioc b (b + w)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  rw [measureReal_union hdisj measurableSet_Ioc]
  have h0 : NullSingletonClass (cauchyMeasure 0 1) := by
    rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]; infer_instance
  have hae : (Set.Ico (-(b + w)) (-b) : Set ℝ) =ᵐ[cauchyMeasure 0 1] Set.Ioc (-(b + w)) (-b) := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null (measure_singleton (-(b + w))) (measure_singleton (-b)))
    simp only [Set.mem_Ico, Set.mem_Ioc, Set.mem_ofPred_eq] at hx
    change x = -(b + w) ∨ x = -b
    by_contra hnot
    rw [not_or] at hnot
    exact hx ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hnot.1), h2.le⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.le, lt_of_le_of_ne h2 hnot.2⟩⟩
  rw [measureReal_congr hae, cauchy01_real_interval (-(b + w)) (-b) (by linarith),
    cauchy01_real_interval b (b + w) (by linarith), Real.arctan_neg, Real.arctan_neg]; ring

private lemma cauchyPDFReal_zero_one (v : ℝ) :
    cauchyPDFReal 0 1 v = 1 / (Real.pi * (1 + v ^ 2)) := by
  rw [cauchyPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one, one_pow]
  rw [add_comm (v ^ 2) 1, ← mul_inv, one_div]

private lemma cauchy_inner_t_integral (b w : ℝ) :
    ∫ t in (0 : ℝ)..w, 1 / ((1 + t ^ 2) * (1 + b ^ 2)) = Real.arctan w / (1 + b ^ 2) := by
  have hrew : (fun t : ℝ ↦ 1 / ((1 + t ^ 2) * (1 + b ^ 2))) =
      fun t : ℝ ↦ (1 + b ^ 2)⁻¹ * (1 / (1 + (t + 0) ^ 2)) := funext fun t ↦ by
    have hmul : (1 + t ^ 2) * (1 + b ^ 2) = (1 + b ^ 2) * (1 + (t + 0) ^ 2) := by ring
    rw [hmul, one_div, mul_inv, one_div]
  rw [hrew, intervalIntegral.integral_const_mul, integral_Ioc_inv_one_add_sq_add 0 _,
    add_zero, Real.arctan_zero, sub_zero]; ring

private lemma cauchy_integral_factor {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (heven : ∀ y, (cauchyMeasure 0 1).real {x | (x, -y) ∈ E} =
      (cauchyMeasure 0 1).real {x | (x, y) ∈ E}) :
    ∫ y, (cauchyMeasure 0 1).real {x | (x, y) ∈ E} ∂cauchyMeasure 0 1 =
      (2 / Real.pi) *
        ∫ v in Set.Ioi (0 : ℝ), (cauchyMeasure 0 1).real {x | (x, v) ∈ E} / (1 + v ^ 2) := by
  let g : ℝ → ℝ := fun v ↦ (cauchyMeasure 0 1).real {x | (x, v) ∈ E}
  have hg_int : Integrable fun v ↦ cauchyPDFReal 0 1 v * g v := by
    refine Integrable.mono' (integrable_cauchyPDFReal 0 (γ := 1)) ?_ ?_
    · exact (measurable_cauchyPDFReal 0 1).aestronglyMeasurable.mul
        ((measurable_measure_prodMk_right hE).ennreal_toReal).aestronglyMeasurable
    · filter_upwards with v
      have hv := (cauchyPDF_pos 0 one_ne_zero v).le
      rw [Real.norm_of_nonneg (mul_nonneg hv measureReal_nonneg)]
      exact mul_le_of_le_one_right hv measureReal_le_one
  rw [integral_cauchyMeasure_eq 0 one_ne_zero g]
  simp_rw [smul_eq_mul]
  have hfeven : ∀ y, cauchyPDFReal 0 1 (-y) * g (-y) = cauchyPDFReal 0 1 y * g y := fun y ↦ by
    have hg_ev : g (-y) = g y := heven y
    rw [cauchyPDFReal_zero_one (-y), cauchyPDFReal_zero_one y, hg_ev]; simp
  rw [integral_even_eq_two_mul_Ioi hg_int hfeven]
  have hcongr : ∫ v in Set.Ioi (0 : ℝ), cauchyPDFReal 0 1 v * g v =
      (1 / Real.pi) * ∫ v in Set.Ioi (0 : ℝ), g v / (1 + v ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [cauchyPDFReal_zero_one, one_div, mul_inv]; ring
  rw [hcongr]; ring

/-- **Example 2a (`sec:Examples`, eq. 235)**: Exact CDF of `V = symmLimitMax X Y` for independent
Standard Cauchy variables `X, Y`. -/
theorem ex2_cauchy_symm_cdf_V {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (cauchyMeasure 0 1) P) (hY : HasLaw Y (cauchyMeasure 0 1) P) (y : ℝ) :
    P.real {ω | symmLimitMax (X ω) (Y ω) ≤ y} =
      if 0 ≤ y then
        (4 / Real.pi ^ 2) * ∫ v in (0 : ℝ)..(y / 2),
          ∫ t in (0 : ℝ)..(y - 2 * v), 1 / ((1 + t ^ 2) * (1 + v ^ 2))
      else 0 := by
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    have hE : {ω | symmLimitMax (X ω) (Y ω) ≤ y} =
        {ω | (X ω, Y ω) ∈ {p : ℝ × ℝ | symmLimitMax p.1 p.2 ≤ y}} := rfl
    rw [hE, prob_pair_eq_integral_snd hXY hX hY (measurableSet_symmLimitMax_le y),
      cauchy_integral_factor (measurableSet_symmLimitMax_le y)
        (fun v ↦ by simp [symmLimitMax_apply, affineAbsMax_apply])]
    have hval : ∀ v ∈ Set.Ioi (0 : ℝ),
        (cauchyMeasure 0 1).real {x | (x, v) ∈ {p : ℝ × ℝ | symmLimitMax p.1 p.2 ≤ y}} /
          (1 + v ^ 2) =
        if v ≤ y / 2 then (2 / Real.pi) * ∫ t in (0 : ℝ)..(y - 2 * v),
          1 / ((1 + t ^ 2) * (1 + v ^ 2)) else 0 := by
      intro v hv
      have hset : {x | (x, v) ∈ {p : ℝ × ℝ | symmLimitMax p.1 p.2 ≤ y}} =
          {x | 2 * |v| ≤ y ∧ x ∈ Set.Icc (-(y - 2 * |v|)) (y - 2 * |v|)} := by
        ext x; change symmLimitMax x v ≤ y ↔ _; rw [symmLimitMax_apply]
        exact affineAbsMax_le_iff (b := 2 * |v|) (by positivity)
      simp only [hset, abs_of_pos hv.out]
      by_cases hvy : v ≤ y / 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvy h]
        have h2v : 2 * v ≤ y := by linarith
        have hsub : {x | 2 * v ≤ y ∧ x ∈ Set.Icc (-(y - 2 * v)) (y - 2 * v)} =
            Set.Icc (-(y - 2 * v)) (y - 2 * v) := by ext x; simp [h2v]
        rw [hsub, cauchy01_real_Icc_symm (y - 2 * v) (by linarith), cauchy_inner_t_integral]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvy]
        have hlt : ¬ (2 * v ≤ y) := by linarith
        simp [hlt]
    rw [setIntegral_congr_fun measurableSet_Ioi hval]
    have hsplit : (∫ v in Set.Ioi (0 : ℝ), if v ≤ y / 2 then (2 / Real.pi) *
          ∫ t in (0 : ℝ)..(y - 2 * v), 1 / ((1 + t ^ 2) * (1 + v ^ 2)) else 0) =
        (2 / Real.pi) * ∫ v in (0 : ℝ)..(y / 2),
          ∫ t in (0 : ℝ)..(y - 2 * v), 1 / ((1 + t ^ 2) * (1 + v ^ 2)) := by
      have hIic : Set.Ioi (0 : ℝ) ∩ Set.Iic (y / 2) = Set.Ioc 0 (y / 2) := by
        ext v; simp [Set.mem_Ioc, Set.mem_Ioi, Set.mem_Iic]
      have hind : (fun v : ℝ ↦ if v ≤ y / 2 then (2 / Real.pi) *
            ∫ t in (0 : ℝ)..(y - 2 * v), 1 / ((1 + t ^ 2) * (1 + v ^ 2)) else 0) =
          (Set.Iic (y / 2)).indicator (fun v ↦ (2 / Real.pi) *
            ∫ t in (0 : ℝ)..(y - 2 * v), 1 / ((1 + t ^ 2) * (1 + v ^ 2))) := by
        ext v; by_cases h : v ≤ y / 2 <;> simp [h]
      rw [hind, setIntegral_indicator measurableSet_Iic, hIic,
        ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]
    rw [hsplit]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    have hemp : {ω | symmLimitMax (X ω) (Y ω) ≤ y} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hy) (symmLimitMax_nonneg _ _)
    rw [hemp, measureReal_empty]

/-- **Example 2b (`sec:Examples`, eq. 239)**: Probability `c_2 = P(W = 0)` that the limit
symmetric Cauchy Toeplitz matrix is singular. -/
theorem ex2_cauchy_symm_c2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (cauchyMeasure 0 1) P) (hY : HasLaw Y (cauchyMeasure 0 1) P) :
    P.real {ω | symmLimitMin (X ω) (Y ω) = 0} =
      (4 / Real.pi ^ 2) * ∫ v in Set.Ioi (0 : ℝ), Real.arctan (2 * v) / (1 + v ^ 2) := by
  have hE : {ω | symmLimitMin (X ω) (Y ω) = 0} =
      {ω | (X ω, Y ω) ∈ {p : ℝ × ℝ | symmLimitMin p.1 p.2 = 0}} := rfl
  rw [hE, prob_pair_eq_integral_snd hXY hX hY measurableSet_symmLimitMin_eq_zero,
    cauchy_integral_factor measurableSet_symmLimitMin_eq_zero
      (fun v ↦ by simp [symmLimitMin_apply])]
  have hcongr : ∫ v in Set.Ioi (0 : ℝ),
        (cauchyMeasure 0 1).real {x | (x, v) ∈ {p : ℝ × ℝ | symmLimitMin p.1 p.2 = 0}} /
          (1 + v ^ 2) =
      (2 / Real.pi) * ∫ v in Set.Ioi (0 : ℝ), Real.arctan (2 * v) / (1 + v ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv_pos : 0 < v := hv
    have hset : {x | (x, v) ∈ {p : ℝ × ℝ | symmLimitMin p.1 p.2 = 0}} =
        Set.Icc (-(2 * v)) (2 * v) := by
      ext x; simpa [symmLimitMin_apply, abs_of_pos hv_pos] using
        affineIntervalMin_eq_zero_iff_Icc (x := x) (b := 2 * v) (by linarith)
    rw [hset, cauchy01_real_Icc_symm (2 * v) (by linarith)]; ring
  rw [hcongr]; ring

private lemma integrableOn_cauchy_W_joint {w : ℝ} :
    IntegrableOn (fun p : ℝ × ℝ ↦ (1 / ((1 + p.2 ^ 2) * (1 + (p.1 + 2 * p.2) ^ 2))))
      (Set.Ioc 0 w ×ˢ Set.Ioi (0 : ℝ)) := by
  have hcont : Continuous
      (fun p : ℝ × ℝ ↦ 1 / ((1 + p.2 ^ 2) * (1 + (p.1 + 2 * p.2) ^ 2))) :=
    Continuous.div continuous_const (by fun_prop) (fun p ↦ by dsimp; positivity)
  have hbound_int : IntegrableOn (fun p : ℝ × ℝ ↦ (1 : ℝ) * (1 + p.2 ^ 2)⁻¹)
      (Set.Ioc 0 w ×ˢ Set.Ioi (0 : ℝ)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mul_prod
      integrable_inv_one_add_sq.integrableOn
  refine Integrable.mono' hbound_int hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p _
  rw [Real.norm_of_nonneg (by positivity), one_mul, ← one_div,
    one_div_le_one_div (by positivity) (by positivity)]
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _))

/-- **Example 2c (`sec:Examples`, eq. 243)**: Positive-part CDF of `W = symmLimitMin X Y`
for independent Standard Cauchy variables `X, Y`. -/
theorem ex2_cauchy_symm_cdf_W_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (cauchyMeasure 0 1) P) (hY : HasLaw Y (cauchyMeasure 0 1) P)
    {w : ℝ} (hw : 0 ≤ w) :
    P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧ symmLimitMin (X ω) (Y ω) ≤ w} =
      ∫ u in (0 : ℝ)..w, (4 / Real.pi ^ 2) *
        ∫ v in Set.Ioi (0 : ℝ), 1 / ((1 + v ^ 2) * (1 + (u + 2 * v) ^ 2)) := by
  have hE : {ω | 0 < symmLimitMin (X ω) (Y ω) ∧ symmLimitMin (X ω) (Y ω) ≤ w} =
      {ω | (X ω, Y ω) ∈
        {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧ symmLimitMin p.1 p.2 ≤ w}} := rfl
  rw [hE, prob_pair_eq_integral_snd hXY hX hY (measurableSet_symmLimitMin_pos_le w),
    cauchy_integral_factor (measurableSet_symmLimitMin_pos_le w)
      (fun v ↦ by simp [symmLimitMin_apply])]
  have hint_joint := integrableOn_cauchy_W_joint (w := w)
  have hcongr_v : ∀ v ∈ Set.Ioi (0 : ℝ),
      (cauchyMeasure 0 1).real
          {x | (x, v) ∈ {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧ symmLimitMin p.1 p.2 ≤ w}} /
          (1 + v ^ 2) =
      (2 / Real.pi) * ∫ u in (0 : ℝ)..w, 1 / ((1 + v ^ 2) * (1 + (u + 2 * v) ^ 2)) := by
    intro v hv
    have hv_pos : 0 < v := hv
    have hset : {x | (x, v) ∈
          {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧ symmLimitMin p.1 p.2 ≤ w}} =
        Set.Ico (-(2 * v + w)) (-(2 * v)) ∪ Set.Ioc (2 * v) (2 * v + w) := by
      ext x; simpa [symmLimitMin_apply, abs_of_pos hv_pos] using
        affineIntervalMin_pos_le_iff (x := x) (b := 2 * v) (w := w) (by linarith)
    have hmeas_int := cauchy01_real_Ico_neg_union_Ioc (2 * v) w (by linarith) hw
    have hint_u : ∫ u in (0 : ℝ)..w, 1 / ((1 + v ^ 2) * (1 + (u + 2 * v) ^ 2)) =
        (Real.arctan (w + 2 * v) - Real.arctan (2 * v)) / (1 + v ^ 2) := by
      have hrew : (fun u : ℝ ↦ 1 / ((1 + v ^ 2) * (1 + (u + 2 * v) ^ 2))) =
          fun u : ℝ ↦ (1 + v ^ 2)⁻¹ * (1 / (1 + (u + 2 * v) ^ 2)) := funext fun u ↦ by
        rw [one_div, mul_inv, one_div]
      rw [hrew, intervalIntegral.integral_const_mul, integral_Ioc_inv_one_add_sq_add (2 * v) w]
      ring
    rw [hset, hmeas_int, hint_u, add_comm w (2 * v)]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_v, integral_const_mul]
  have hswap : ∫ v in Set.Ioi (0 : ℝ), ∫ u in (0 : ℝ)..w,
        1 / ((1 + v ^ 2) * (1 + (u + 2 * v) ^ 2)) =
      ∫ u in (0 : ℝ)..w, ∫ v in Set.Ioi (0 : ℝ),
        1 / ((1 + v ^ 2) * (1 + (u + 2 * v) ^ 2)) := by
    simp_rw [intervalIntegral.integral_of_le hw]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_joint
    exact (integral_integral_swap hint_joint).symm
  rw [hswap, intervalIntegral.integral_const_mul (μ := volume) (a := (0 : ℝ)) (b := w)
    (r := (4 / Real.pi ^ 2))]; ring

/-- **Example 2d (`sec:Examples`, eq. 248)**: The true probability of `{0 < W ∧ V / W ≤ 1}`
is `0` whenever `Y` has the Standard Cauchy distribution (hence `P(Y = 0) = 0`), since `W < V`
whenever `W > 0` and `Y ≠ 0`. -/
theorem ex2_cauchy_symm_ratio_le_one_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hY : HasLaw Y (cauchyMeasure 0 1) P) :
    P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
      symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ 1} = 0 := by
  have h0 : NullSingletonClass (cauchyMeasure 0 1) := by
    rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]; infer_instance
  have hy0 : P {ω | Y ω = 0} = 0 := by
    have hpre : {ω | Y ω = 0} = Y ⁻¹' {(0 : ℝ)} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hY.aemeasurable (MeasurableSet.singleton 0),
      hY.map_eq]
    exact measure_singleton 0
  rw [measureReal_eq_zero_iff]
  exact measure_mono_null (symm_ratio_le_one_subset_snd_eq_zero X Y) hy0

/-! ### 4. Wave 3 Additions for Examples 1 & 2 (`sec:Examples`, items 1–2) -/

/-- **Example 1e (`sec:Examples`, item 1, disproof of exact-one limit)**: For symmetric Rademacher
entries, `P(σ_min(T_n^{(3)}) = 0)` oscillates between `0` (when `¬ 3 ∣ n + 1`, e.g. `n = 3 * k`)
and `1` (when `3 ∣ n + 1`), so it does NOT converge to `1` as `n → ∞` (disproving `main.tex`
line 230). -/
theorem ex1_rademacher_symm_not_tendsto_prob_min_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : HasLaw X rademacherMeasure P) (hY : HasLaw Y rademacherMeasure P) :
    ¬ Tendsto (fun n ↦ P.real {ω |
      minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) = 0}) atTop (nhds 1) := by
  intro htend
  have hfreq : ∃ᶠ n in atTop,
      P.real {ω | minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) = 0} = 0 := by
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨3 * (N + 1), by omega, ?_⟩
    rw [ex1_rademacher_symm_finite_n_singular_iff hX hY (by omega),
      ite_eq_right_iff.mpr fun hdvd ↦ False.elim (by omega)]
  have hnhds : ∀ᶠ n in atTop,
      1 / 2 < P.real {ω | minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) = 0} :=
    htend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨n, hn_gt, hn_eq⟩ := hnhds.and_frequently hfreq |>.exists
  linarith

/-- Non-vacuity witness on `Ω := ℝ × ℝ`, `P := rademacherMeasure.prod rademacherMeasure`,
`X := Prod.fst`, `Y := Prod.snd` jointly satisfying all hypotheses of Example 1, the
disproof `ex1_rademacher_symm_not_tendsto_prob_min_eq_zero`, and
`ex1_rademacher_symm_tendsto_singular`. -/
theorem ex1_rademacher_symm_nonvacuity :
    let P : Measure (ℝ × ℝ) := rademacherMeasure.prod rademacherMeasure
    let X : ℝ × ℝ → ℝ := Prod.fst
    let Y : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧
      IndepFun X Y P ∧
      HasLaw X rademacherMeasure P ∧
      HasLaw Y rademacherMeasure P ∧
      ¬ Tendsto (fun n ↦ P.real {ω |
        minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) = 0}) atTop (nhds 1) ∧
      ∀ ε > 0, Tendsto (fun n ↦ P.real {ω |
        minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ ε}) atTop (nhds 1) := by
  dsimp only
  have hP : IsProbabilityMeasure (rademacherMeasure.prod rademacherMeasure) := inferInstance
  have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) rademacherMeasure
      (rademacherMeasure.prod rademacherMeasure) :=
    (measurePreserving_fst (μ := rademacherMeasure) (ν := rademacherMeasure)).hasLaw
  have hY : HasLaw (Prod.snd : ℝ × ℝ → ℝ) rademacherMeasure
      (rademacherMeasure.prod rademacherMeasure) :=
    (measurePreserving_snd (μ := rademacherMeasure) (ν := rademacherMeasure)).hasLaw
  have hXY : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd
      (rademacherMeasure.prod rademacherMeasure) :=
    indepFun_prod measurable_id measurable_id
  exact ⟨hP, hXY, hX, hY,
    ex1_rademacher_symm_not_tendsto_prob_min_eq_zero hX hY,
    fun _ hε ↦ ex1_rademacher_symm_tendsto_singular hX hY hε⟩

private lemma integrableOn_arctan_two_mul_div_one_add_sq :
    IntegrableOn (fun v : ℝ ↦ Real.arctan (2 * v) / (1 + v ^ 2)) (Set.Ioi (0 : ℝ)) := by
  have hcont : Continuous (fun v : ℝ ↦ Real.arctan (2 * v) / (1 + v ^ 2)) :=
    (Real.continuous_arctan.comp (continuous_const.mul continuous_id)).div
      (continuous_const.add (continuous_id.pow 2)) (fun v ↦ by dsimp; positivity)
  refine (integrable_inv_one_add_sq.const_mul (Real.pi / 2)).integrableOn.mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv_pos : 0 < v := hv
  rw [Real.norm_of_nonneg (div_nonneg (Real.arctan_nonneg.mpr (by positivity)) (by positivity))]
  exact div_le_div_of_nonneg_right (Real.arctan_lt_pi_div_two (2 * v)).le (by positivity)

private lemma cauchy_c2_integral_bounds :
    Real.pi ^ 2 / 8 < ∫ v in Set.Ioi (0 : ℝ), Real.arctan (2 * v) / (1 + v ^ 2) ∧
      ∫ v in Set.Ioi (0 : ℝ), Real.arctan (2 * v) / (1 + v ^ 2) < Real.pi ^ 2 / 4 := by
  have hint := integrableOn_arctan_two_mul_div_one_add_sq
  have hpi_int : IntegrableOn (fun v : ℝ ↦ (Real.pi / 2) * (1 + v ^ 2)⁻¹) (Set.Ioi (0 : ℝ)) :=
    (integrable_inv_one_add_sq.const_mul (Real.pi / 2)).integrableOn
  have hpi_val : ∫ v in Set.Ioi (0 : ℝ), (Real.pi / 2) * (1 + v ^ 2)⁻¹ = Real.pi ^ 2 / 4 := by
    rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]; ring
  have hlt : ∫ v in Set.Ioi (0 : ℝ), Real.arctan (2 * v) / (1 + v ^ 2) < Real.pi ^ 2 / 4 := by
    rw [← hpi_val]
    have hdiff_pos : 0 < ∫ v in Set.Ioi (0 : ℝ),
        ((Real.pi / 2) * (1 + v ^ 2)⁻¹ - Real.arctan (2 * v) / (1 + v ^ 2)) := by
      have hdiff_cont : ContinuousOn
          (fun v : ℝ ↦ (Real.pi / 2) * (1 + v ^ 2)⁻¹ - Real.arctan (2 * v) / (1 + v ^ 2))
          (Set.Ioi (0 : ℝ)) :=
        ((continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun v ↦ by dsimp; positivity))).sub
          ((Real.continuous_arctan.comp (continuous_const.mul continuous_id)).div
            (continuous_const.add (continuous_id.pow 2))
            (fun v ↦ by dsimp; positivity))).continuousOn
      refine integral_pos_of_continuousOn_Ioi hdiff_cont (fun v _ ↦ ?_) (hpi_int.sub hint)
        (x₀ := (1 : ℝ)) (by simp) ?_
      · rw [sub_nonneg]
        exact div_le_div_of_nonneg_right (Real.arctan_lt_pi_div_two (2 * v)).le (by positivity)
      · rw [sub_pos]
        exact div_lt_div_of_pos_right (Real.arctan_lt_pi_div_two _) (by positivity)
    rw [integral_sub hpi_int hint] at hdiff_pos
    linarith
  have hbase : IntegrableOn (fun v : ℝ ↦ Real.arctan v / (1 + v ^ 2)) (Set.Ioi (0 : ℝ)) := by
    have hcont : Continuous (fun v : ℝ ↦ Real.arctan v / (1 + v ^ 2)) :=
      Real.continuous_arctan.div (continuous_const.add (continuous_id.pow 2))
        (fun v ↦ by dsimp; positivity)
    refine hpi_int.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := hv
    rw [Real.norm_of_nonneg (div_nonneg (Real.arctan_nonneg.mpr hv_pos.le) (by positivity))]
    exact div_le_div_of_nonneg_right (Real.arctan_lt_pi_div_two v).le (by positivity)
  have hbase_val : ∫ v in Set.Ioi (0 : ℝ), Real.arctan v / (1 + v ^ 2) = Real.pi ^ 2 / 8 := by
    let F : ℝ → ℝ := fun v ↦ (Real.arctan v) ^ 2 / 2
    have hderiv : ∀ v ∈ Set.Ioi (0 : ℝ), HasDerivAt F (Real.arctan v / (1 + v ^ 2)) v := by
      intro v _
      have hpow := (Real.hasDerivAt_arctan v).pow 2
      have hdiv := hpow.div_const 2
      convert hdiv using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have hcont0 : ContinuousWithinAt F (Set.Ici 0) 0 :=
      (((Real.continuous_arctan.pow 2).div_const 2).continuousAt).continuousWithinAt
    have htend : Tendsto F atTop (nhds ((Real.pi / 2) ^ 2 / 2)) := by
      have h1 := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
      exact (h1.pow 2).div_const 2
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hbase htend]
    simp only [F, Real.arctan_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero]
    ring
  have hgt : Real.pi ^ 2 / 8 < ∫ v in Set.Ioi (0 : ℝ), Real.arctan (2 * v) / (1 + v ^ 2) := by
    rw [← hbase_val]
    have hdiff_pos : 0 < ∫ v in Set.Ioi (0 : ℝ),
        (Real.arctan (2 * v) / (1 + v ^ 2) - Real.arctan v / (1 + v ^ 2)) := by
      have hdiff_cont : ContinuousOn
          (fun v : ℝ ↦ Real.arctan (2 * v) / (1 + v ^ 2) - Real.arctan v / (1 + v ^ 2))
          (Set.Ioi (0 : ℝ)) :=
        (((Real.continuous_arctan.comp (continuous_const.mul continuous_id)).div
            (continuous_const.add (continuous_id.pow 2)) (fun v ↦ by dsimp; positivity)).sub
          (Real.continuous_arctan.div (continuous_const.add (continuous_id.pow 2))
            (fun v ↦ by dsimp; positivity))).continuousOn
      refine integral_pos_of_continuousOn_Ioi hdiff_cont (fun v hv ↦ ?_) (hint.sub hbase)
        (x₀ := (1 : ℝ)) (by simp) ?_
      · have hv_pos : 0 < v := hv
        rw [sub_nonneg]
        exact div_le_div_of_nonneg_right
          (Real.arctan_lt_arctan_iff.mpr (by linarith)).le (by positivity)
      · rw [sub_pos]
        exact div_lt_div_of_pos_right (Real.arctan_lt_arctan_iff.mpr (by norm_num)) (by positivity)
    rw [integral_sub hint hbase] at hdiff_pos
    linarith
  exact ⟨hgt, hlt⟩

/-- **Example 2b' (`sec:Examples`, eq. 239)**: Strict probability bounds `1 / 2 < c_2 < 1` for the
Cauchy singularity constant `c_2 = P(W = 0)`. -/
theorem ex2_cauchy_symm_c2_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (cauchyMeasure 0 1) P) (hY : HasLaw Y (cauchyMeasure 0 1) P) :
    1 / 2 < P.real {ω | symmLimitMin (X ω) (Y ω) = 0} ∧
      P.real {ω | symmLimitMin (X ω) (Y ω) = 0} < 1 := by
  rw [ex2_cauchy_symm_c2 hXY hX hY]
  obtain ⟨hlo, hhi⟩ := cauchy_c2_integral_bounds
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  constructor
  · calc (1 / 2 : ℝ) = (4 / Real.pi ^ 2) * (Real.pi ^ 2 / 8) := by
          field_simp [hpi2.ne']; norm_num
      _ < (4 / Real.pi ^ 2) * ∫ v in Set.Ioi (0 : ℝ), Real.arctan (2 * v) / (1 + v ^ 2) := by
          gcongr
  · calc (4 / Real.pi ^ 2) * ∫ v in Set.Ioi (0 : ℝ), Real.arctan (2 * v) / (1 + v ^ 2)
        < (4 / Real.pi ^ 2) * (Real.pi ^ 2 / 4) := by gcongr
      _ = 1 := by field_simp [hpi2.ne']

private lemma symmLimitMin_pos_iff_ne_zero (x y : ℝ) :
    0 < symmLimitMin x y ↔ symmLimitMin x y ≠ 0 :=
  ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (symmLimitMin_nonneg x y) (Ne.symm h)⟩

private lemma prob_W_pos_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (cauchyMeasure 0 1) P) (hY : HasLaw Y (cauchyMeasure 0 1) P) :
    P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} =
      1 - P.real {ω | symmLimitMin (X ω) (Y ω) = 0} := by
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) ((cauchyMeasure 0 1).prod (cauchyMeasure 0 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hXY
  have hmeas0 : MeasurableSet {p : ℝ × ℝ | symmLimitMin p.1 p.2 = 0} :=
    measurableSet_symmLimitMin_eq_zero
  have hmeas_pos : MeasurableSet {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2} :=
    measurableSet_Ioi.preimage (measurable_symmLimitMin measurable_fst measurable_snd)
  rw [hprod.measureReal_eq (p := fun p ↦ 0 < symmLimitMin p.1 p.2) hmeas_pos,
    hprod.measureReal_eq (p := fun p ↦ symmLimitMin p.1 p.2 = 0) hmeas0]
  have hcompl : {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2} =
      {p : ℝ × ℝ | symmLimitMin p.1 p.2 = 0}ᶜ := by
    ext p; exact symmLimitMin_pos_iff_ne_zero p.1 p.2
  rw [hcompl, measureReal_compl hmeas0, probReal_univ]

/-- **Example 2b'' (`sec:Examples`, lines 241–243)**: Positive-part event mass
`P(W > 0) = 1 - P(W = 0)` and strict positivity `0 < P(W > 0)` in the symmetric Cauchy case. -/
theorem ex2_cauchy_symm_prob_W_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (cauchyMeasure 0 1) P) (hY : HasLaw Y (cauchyMeasure 0 1) P) :
    P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} = 1 - P.real {ω | symmLimitMin (X ω) (Y ω) = 0} ∧
      0 < P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} := by
  have heq : P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} =
      1 - P.real {ω | symmLimitMin (X ω) (Y ω) = 0} :=
    prob_W_pos_eq_one_sub hXY hX hY
  exact ⟨heq, by rw [heq]; linarith [(ex2_cauchy_symm_c2_bounds hXY hX hY).2]⟩

/-- **Example 2c' (`sec:Examples`, eqs. 241–243)**: Conditional positive-part CDF of `W` given
`W > 0` for independent Standard Cauchy entries. -/
theorem ex2_cauchy_symm_cond_cdf_W_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (cauchyMeasure 0 1) P) (hY : HasLaw Y (cauchyMeasure 0 1) P)
    {w : ℝ} (hw : 0 ≤ w) :
    P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧ symmLimitMin (X ω) (Y ω) ≤ w} /
        P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} =
      ∫ u in (0 : ℝ)..w,
        (4 / (Real.pi ^ 2 * (1 - P.real {ω | symmLimitMin (X ω) (Y ω) = 0}))) *
          ∫ v in Set.Ioi (0 : ℝ), 1 / ((1 + v ^ 2) * (1 + (u + 2 * v) ^ 2)) := by
  rw [prob_W_pos_eq_one_sub hXY hX hY, ex2_cauchy_symm_cdf_W_pos hXY hX hY hw]
  have hfun :
      (fun u : ℝ ↦ (4 / (Real.pi ^ 2 * (1 - P.real {ω | symmLimitMin (X ω) (Y ω) = 0}))) *
        ∫ v in Set.Ioi (0 : ℝ), 1 / ((1 + v ^ 2) * (1 + (u + 2 * v) ^ 2))) =
      fun u : ℝ ↦ ((4 / Real.pi ^ 2) *
        ∫ v in Set.Ioi (0 : ℝ), 1 / ((1 + v ^ 2) * (1 + (u + 2 * v) ^ 2))) /
          (1 - P.real {ω | symmLimitMin (X ω) (Y ω) = 0}) := by
    ext u; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hfun, intervalIntegral.integral_div]

private lemma cauchy_W_density_continuous :
    Continuous (fun u : ℝ ↦ ∫ v in Set.Ioi (0 : ℝ), 1 / ((1 + v ^ 2) * (1 + (u + 2 * v) ^ 2))) := by
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
  refine continuousAt_of_dominated (bound := fun v ↦ (1 + v ^ 2)⁻¹) ?_ ?_
    integrable_inv_one_add_sq.integrableOn ?_
  · exact Filter.Eventually.of_forall fun u ↦ (Continuous.div continuous_const
      (by fun_prop) (fun v ↦ by dsimp; positivity)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u ↦ ae_of_all _ fun v ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
  · filter_upwards with v
    exact (Continuous.div continuous_const (by fun_prop)
      (fun u ↦ by dsimp; positivity)).continuousAt

/-- **Example 2c'' (`sec:Examples`, eq. 243)**: Leibniz-rule derivative of the conditional CDF of
`W` given `W > 0`, giving the density `f_{W 1_{W > 0}}(w)` in eq. (243) for `0 < w`. -/
theorem ex2_cauchy_symm_hasDerivAt_cond_cdf_W_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (cauchyMeasure 0 1) P) (hY : HasLaw Y (cauchyMeasure 0 1) P)
    {w : ℝ} (hw : 0 < w) :
    HasDerivAt
      (fun u ↦ P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧ symmLimitMin (X ω) (Y ω) ≤ u} /
        P.real {ω | 0 < symmLimitMin (X ω) (Y ω)})
      ((4 / (Real.pi ^ 2 * (1 - P.real {ω | symmLimitMin (X ω) (Y ω) = 0}))) *
        ∫ v in Set.Ioi (0 : ℝ), 1 / ((1 + v ^ 2) * (1 + (w + 2 * v) ^ 2))) w := by
  let k : ℝ := 4 / (Real.pi ^ 2 * (1 - P.real {ω | symmLimitMin (X ω) (Y ω) = 0}))
  let g : ℝ → ℝ := fun u ↦ ∫ v in Set.Ioi (0 : ℝ), 1 / ((1 + v ^ 2) * (1 + (u + 2 * v) ^ 2))
  have hg_cont : Continuous (fun u ↦ k * g u) := continuous_const.mul cauchy_W_density_continuous
  have hderiv : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, k * g t) (k * g w) w :=
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 w)
      (hg_cont.stronglyMeasurableAtFilter _ _)
      hg_cont.continuousAt
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hw] with u hu
  exact ex2_cauchy_symm_cond_cdf_W_pos hXY hX hY (le_of_lt hu)

/-- **Counterexample for eq. (248) (`sec:Examples`, item 2)**: Evaluating the naive
product-density integral of eq. (248) at `z = 1`—including the exact prefactor
`16 / (π ^ 4 * (1 - c_2))` where `c_2 = (4 / π ^ 2) ∫_0^∞ arctan(2v)/(1 + v^2) dv < 1`—yields
a strictly positive real number, contradicting `ex2_cauchy_symm_ratio_le_one_eq_zero`
(`P(W > 0, V / W ≤ 1) = 0`). -/
theorem counterexample_ex2_eq248 :
    let c2 : ℝ := (4 / Real.pi ^ 2) * ∫ v in Set.Ioi (0 : ℝ), Real.arctan (2 * v) / (1 + v ^ 2)
    c2 < 1 ∧
      0 < (16 / (Real.pi ^ 4 * (1 - c2))) * ∫ w in Set.Ioi (0 : ℝ),
        (∫ u in (0 : ℝ)..(w / 2), ∫ t in (0 : ℝ)..(w - 2 * u),
          1 / ((1 + t ^ 2) * (1 + u ^ 2))) *
        (∫ v in Set.Ioi (0 : ℝ), 1 / ((1 + v ^ 2) * (1 + (w + 2 * v) ^ 2))) := by
  dsimp only
  have hc2_lt : (4 / Real.pi ^ 2) *
      ∫ v in Set.Ioi (0 : ℝ), Real.arctan (2 * v) / (1 + v ^ 2) < 1 := by
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    calc (4 / Real.pi ^ 2) * ∫ v in Set.Ioi (0 : ℝ), Real.arctan (2 * v) / (1 + v ^ 2)
        < (4 / Real.pi ^ 2) * (Real.pi ^ 2 / 4) := by gcongr; exact cauchy_c2_integral_bounds.2
      _ = 1 := by field_simp [hpi2.ne']
  refine ⟨hc2_lt, mul_pos (div_pos (by positivity) (mul_pos (pow_pos Real.pi_pos 4)
    (sub_pos.mpr hc2_lt))) ?_⟩
  let A : ℝ → ℝ := fun w ↦ ∫ u in (0 : ℝ)..(w / 2),
    ∫ t in (0 : ℝ)..(w - 2 * u), 1 / ((1 + t ^ 2) * (1 + u ^ 2))
  let B : ℝ → ℝ := fun w ↦ ∫ v in Set.Ioi (0 : ℝ),
    1 / ((1 + v ^ 2) * (1 + (w + 2 * v) ^ 2))
  have hB_int : ∀ w ≥ 0, IntegrableOn (fun v : ℝ ↦ 1 / ((1 + v ^ 2) * (1 + (w + 2 * v) ^ 2)))
      (Set.Ioi (0 : ℝ)) := fun w _ ↦ by
    have hcont : Continuous (fun v : ℝ ↦ 1 / ((1 + v ^ 2) * (1 + (w + 2 * v) ^ 2))) :=
      Continuous.div continuous_const (by fun_prop) (fun v ↦ by dsimp; positivity)
    refine integrable_inv_one_add_sq.integrableOn.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    rw [Real.norm_of_nonneg (by positivity), ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
  have hA_eq : ∀ w : ℝ, A w = ∫ u in (0 : ℝ)..(w / 2), Real.arctan (w - 2 * u) / (1 + u ^ 2) :=
    fun w ↦ intervalIntegral.integral_congr fun u _ ↦ cauchy_inner_t_integral u (w - 2 * u)
  have hA_cont : ContinuousOn A (Set.Ioi (0 : ℝ)) := by
    refine ContinuousOn.congr ?_ (fun w _ ↦ hA_eq w)
    have hcont2 : Continuous (Function.uncurry
        fun (w u : ℝ) ↦ Real.arctan (w - 2 * u) / (1 + u ^ 2)) :=
      (Real.continuous_arctan.comp (continuous_fst.sub (continuous_const.mul continuous_snd))).div
        (continuous_const.add (continuous_snd.pow 2)) (fun p ↦ by dsimp; positivity)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hcont2 (continuous_id.div_const 2)).continuousOn
  have hB_cont : ContinuousOn B (Set.Ioi (0 : ℝ)) := cauchy_W_density_continuous.continuousOn
  have hA_nonneg : ∀ w ∈ Set.Ioi (0 : ℝ), 0 ≤ A w := fun w hw ↦
    intervalIntegral.integral_nonneg (by linarith [hw.out]) fun u hu ↦
      intervalIntegral.integral_nonneg (by linarith [hu.2]) fun t _ ↦ by positivity
  have hB_nonneg : ∀ w ∈ Set.Ioi (0 : ℝ), 0 ≤ B w := fun w _ ↦
    setIntegral_nonneg measurableSet_Ioi fun v _ ↦ by positivity
  have hA_le : ∀ w ∈ Set.Ioi (0 : ℝ), A w ≤ (Real.pi / 2) ^ 2 := fun w hw ↦ by
    have hcontA2 : Continuous (fun u : ℝ ↦ Real.arctan (w - 2 * u) / (1 + u ^ 2)) :=
      (Real.continuous_arctan.comp (continuous_const.sub (continuous_const.mul continuous_id))).div
        (continuous_const.add (continuous_id.pow 2)) (fun u ↦ by dsimp; positivity)
    calc A w = ∫ u in (0 : ℝ)..(w / 2), Real.arctan (w - 2 * u) / (1 + u ^ 2) := hA_eq w
      _ ≤ ∫ u in (0 : ℝ)..(w / 2), (Real.pi / 2) * (1 + u ^ 2)⁻¹ := by
          refine intervalIntegral.integral_mono_on (by linarith [hw.out])
            (hcontA2.intervalIntegrable _ _)
            ((continuous_const.mul (Continuous.inv₀ (by fun_prop)
              (fun u ↦ by dsimp; positivity))).intervalIntegrable _ _) fun u _ ↦ ?_
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (Real.arctan_lt_pi_div_two _).le
            (inv_nonneg.mpr (add_nonneg zero_le_one (sq_nonneg u)))
      _ ≤ (Real.pi / 2) ^ 2 := by
          rw [intervalIntegral.integral_const_mul]
          have hrew : (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) = fun u ↦ 1 / (1 + (u + 0) ^ 2) :=
            funext fun u ↦ by simp
          rw [hrew, integral_Ioc_inv_one_add_sq_add 0 (w / 2), add_zero, Real.arctan_zero, sub_zero]
          nlinarith [(Real.arctan_lt_pi_div_two (w / 2)).le, Real.pi_pos]
  have hF_int : IntegrableOn (fun w ↦ A w * B w) (Set.Ioi (0 : ℝ)) := by
    have hB_prod : IntegrableOn B (Set.Ioi (0 : ℝ)) := by
      have h2d : IntegrableOn
          (fun p : ℝ × ℝ ↦ 1 / ((1 + p.2 ^ 2) * (1 + (p.1 + 2 * p.2) ^ 2)))
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
        have hcont2d : Continuous
            (fun p : ℝ × ℝ ↦ 1 / ((1 + p.2 ^ 2) * (1 + (p.1 + 2 * p.2) ^ 2))) :=
          Continuous.div continuous_const (by fun_prop) (fun p ↦ by dsimp; positivity)
        have hbound2 : IntegrableOn (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)
            (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact integrable_inv_one_add_sq.integrableOn.mul_prod
            integrable_inv_one_add_sq.integrableOn
        refine Integrable.mono' hbound2 hcont2d.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
        rw [Real.norm_of_nonneg (by positivity), one_div, mul_inv,
          mul_comm (1 + p.2 ^ 2)⁻¹ (1 + (p.1 + 2 * p.2) ^ 2)⁻¹]
        exact mul_le_mul (inv_anti₀ (by positivity) (by nlinarith [hp.1.out, hp.2.out]))
          le_rfl (by positivity) (by positivity)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2d
      exact h2d.integral_prod_left
    refine (hB_prod.const_mul ((Real.pi / 2) ^ 2)).mono'
      ((hA_cont.mul hB_cont).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    rw [Real.norm_of_nonneg (mul_nonneg (hA_nonneg w hw) (hB_nonneg w hw))]
    exact mul_le_mul_of_nonneg_right (hA_le w hw) (hB_nonneg w hw)
  refine integral_pos_of_continuousOn_Ioi (hA_cont.mul hB_cont)
    (fun w hw ↦ mul_nonneg (hA_nonneg w hw) (hB_nonneg w hw)) hF_int (x₀ := (2 : ℝ)) (by simp) ?_
  have hA2 : 0 < A 2 := by
    let gA : ℝ → ℝ := fun u ↦ Real.arctan (2 - 2 * u) / (1 + u ^ 2)
    have hA_eq2 : A 2 = ∫ u in (0 : ℝ)..1, gA u := by
      rw [hA_eq 2, show (2 / 2 : ℝ) = 1 by norm_num]
    have hgA_cont : Continuous gA :=
      (Real.continuous_arctan.comp (continuous_const.sub (continuous_const.mul continuous_id))).div
        (continuous_const.add (continuous_id.pow 2)) fun u ↦ by dsimp; positivity
    rw [hA_eq2, intervalIntegral.integral_of_le zero_le_one]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hgA_cont.integrableOn_Ioc).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact div_nonneg (Real.arctan_nonneg.mpr (by linarith [hu.2])) (by positivity)
    · have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support gA ∩ Set.Ioc 0 1 := fun u hu ↦
        ⟨Function.mem_support.mpr (ne_of_gt (div_pos (Real.arctan_pos.mpr (by linarith [hu.2]))
          (by positivity))), hu.1, hu.2.le⟩
      have hpos_u : 0 < volume (Set.Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; simp
      exact lt_of_lt_of_le hpos_u (measure_mono hsub)
  have hB2 : 0 < B 2 :=
    integral_pos_of_continuousOn_Ioi (Continuous.div continuous_const (by fun_prop)
        (fun v ↦ by dsimp; positivity)).continuousOn
      (fun v _ ↦ by positivity) (hB_int 2 (by norm_num)) (x₀ := (1 : ℝ)) (by simp) (by positivity)
  exact mul_pos hA2 hB2

/-- **Example 2d' (`sec:Examples`, eq. 248, `z ≤ 1`)**: For every `z ≤ 1` and independent
Standard Cauchy entries `X, Y`, the joint probability `P(0 < W ∧ V / W ≤ z)` equals `0`, the
denominator satisfies `0 < P(W > 0)`, and the conditional probability
`P(0 < W ∧ V / W ≤ z) / P(W > 0)` equals `0`. -/
theorem ex2_cauchy_symm_ratio_le_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (cauchyMeasure 0 1) P) (hY : HasLaw Y (cauchyMeasure 0 1) P)
    {z : ℝ} (hz : z ≤ 1) :
    P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
      symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z} = 0 ∧
      0 < P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} ∧
      P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
        symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z} /
        P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} = 0 := by
  have hsub : {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
      symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z} ⊆
      {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
        symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ 1} :=
    fun ω ⟨hpos, hle⟩ ↦ ⟨hpos, le_trans hle hz⟩
  have h0 : P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
      symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z} = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    calc P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
          symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z}
        ≤ P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
          symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ 1} := measureReal_mono hsub
      _ = 0 := ex2_cauchy_symm_ratio_le_one_eq_zero hY
  exact ⟨h0, (ex2_cauchy_symm_prob_W_pos hXY hX hY).2, by rw [h0, zero_div]⟩

private lemma symm_pos_and_ratio_gt_one_iff {x y z : ℝ} (hy : 0 < |y|) (_hz : 1 < z) :
    0 < symmLimitMin x y ∧ symmLimitMax x y / symmLimitMin x y ≤ z ↔
      2 * |y| < |x| ∧ |y| ≤ (z - 1) * (|x| - 2 * |y|) / 4 := by
  have hb : 0 < 2 * |y| := by positivity
  by_cases hroot : affineRootInUnit x (2 * |y|)
  · rw [symmLimitMin_apply, affineIntervalMin_of_root hroot]
    have hmem : x ∈ Set.Icc (-(2 * |y|)) (2 * |y|) :=
      (affineIntervalMin_eq_zero_iff_Icc hb).mp (affineIntervalMin_of_root hroot)
    have habs : ¬ (2 * |y| < |x|) := not_lt.mpr (abs_le.mpr hmem)
    simp [habs]
  · have hnot : x ∉ Set.Icc (-(2 * |y|)) (2 * |y|) := fun hmem ↦
      hroot ((affineRootInUnit_iff x (2 * |y|)).mpr
        ⟨hb.ne', (le_div_iff₀ hb).mpr (by linarith [hmem.2]),
          (div_le_iff₀ hb).mpr (by linarith [hmem.1])⟩)
    have hgt : 2 * |y| < |x| := by
      by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)
    have hW : symmLimitMin x y = |x| - 2 * |y| := by
      rw [symmLimitMin_apply, affineIntervalMin_of_not_root hroot, affineAbsMin_apply]
      rcases le_total 0 x with hx | hx
      · have h1 : 0 ≤ x - 2 * |y| := by rw [abs_of_nonneg hx] at hgt; linarith
        have h2 : 0 ≤ x + 2 * |y| := by positivity
        rw [abs_of_nonneg h1, abs_of_nonneg h2, min_eq_left (by linarith), abs_of_nonneg hx]
      · have h1 : x + 2 * |y| ≤ 0 := by rw [abs_of_nonpos hx] at hgt; linarith
        have h2 : x - 2 * |y| ≤ 0 := by linarith [abs_nonneg y]
        rw [abs_of_nonpos h2, abs_of_nonpos h1, min_eq_right (by linarith),
          abs_of_nonpos hx]; ring
    have hV : symmLimitMax x y = |x| + 2 * |y| := by
      rw [symmLimitMax_apply, affineAbsMax_apply]
      rcases le_total 0 x with hx | hx
      · have h1 : 0 ≤ x - 2 * |y| := by rw [abs_of_nonneg hx] at hgt; linarith
        have h2 : 0 ≤ x + 2 * |y| := by positivity
        rw [abs_of_nonneg h1, abs_of_nonneg h2, max_eq_right (by linarith), abs_of_nonneg hx]
      · have h1 : x + 2 * |y| ≤ 0 := by rw [abs_of_nonpos hx] at hgt; linarith
        have h2 : x - 2 * |y| ≤ 0 := by linarith [abs_nonneg y]
        rw [abs_of_nonpos h2, abs_of_nonpos h1, max_eq_left (by linarith),
          abs_of_nonpos hx]; ring
    rw [hW, hV]
    have hW_pos : 0 < |x| - 2 * |y| := sub_pos.mpr hgt
    rw [div_le_iff₀ hW_pos]
    constructor
    · rintro ⟨_, hle⟩; exact ⟨hgt, by linarith⟩
    · rintro ⟨_, hle⟩; exact ⟨hW_pos, by linarith⟩

private lemma measurableSet_symm_ratio_le (z : ℝ) :
    MeasurableSet {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧
      symmLimitMax p.1 p.2 / symmLimitMin p.1 p.2 ≤ z} :=
  (measurableSet_Ioi.preimage (measurable_symmLimitMin measurable_fst measurable_snd)).inter
    (measurableSet_Iic.preimage ((measurable_symmLimitMax measurable_fst measurable_snd).div
      (measurable_symmLimitMin measurable_fst measurable_snd)))

private lemma cauchy_ratio_gt_one_2d_integrable {z : ℝ} (_hz : 1 < z) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ 1 / ((1 + p.2 ^ 2) * (1 + (p.1 + 2 * p.2) ^ 2)))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ (z - 1) * p.1 / 4} := by
  have hcont : Continuous
      (fun p : ℝ × ℝ ↦ 1 / ((1 + p.2 ^ 2) * (1 + (p.1 + 2 * p.2) ^ 2))) :=
    Continuous.div continuous_const (by fun_prop) (fun p ↦ by dsimp; positivity)
  have h2d : IntegrableOn
      (fun p : ℝ × ℝ ↦ 1 / ((1 + p.2 ^ 2) * (1 + (p.1 + 2 * p.2) ^ 2)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    have hbound2 : IntegrableOn (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact integrable_inv_one_add_sq.integrableOn.mul_prod
        integrable_inv_one_add_sq.integrableOn
    refine Integrable.mono' hbound2 hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    rw [Real.norm_of_nonneg (by positivity), one_div, mul_inv,
      mul_comm (1 + p.2 ^ 2)⁻¹ (1 + (p.1 + 2 * p.2) ^ 2)⁻¹]
    exact mul_le_mul (inv_anti₀ (by positivity) (by nlinarith [hp.1.out, hp.2.out]))
      le_rfl (by positivity) (by positivity)
  exact h2d.mono_set fun p hp ↦ ⟨hp.1, hp.2.1⟩

private lemma integral_Ioi_inv_one_add_add_sq (c s : ℝ) :
    ∫ w in Set.Ioi s, (1 + (w + c) ^ 2)⁻¹ = Real.pi / 2 - Real.arctan (s + c) := by
  let F : ℝ → ℝ := fun w ↦ Real.arctan (w + c)
  have hderiv : ∀ w ∈ Set.Ioi s, HasDerivAt F (1 + (w + c) ^ 2)⁻¹ w := fun w _ ↦ by
    simpa [F, one_div] using hasDerivAt_arctan_add c w
  have hcont : ContinuousWithinAt F (Set.Ici s) s :=
    (Real.continuous_arctan.comp
      (continuous_id.add continuous_const)).continuousAt.continuousWithinAt
  have hint : IntegrableOn (fun w : ℝ ↦ (1 + (w + c) ^ 2)⁻¹) (Set.Ioi s) := by
    have hcomp :=
      ((measurePreserving_add_right (volume : Measure ℝ) c).integrable_comp_emb
        (Homeomorph.addRight c).measurableEmbedding (g := fun u : ℝ ↦ (1 + u ^ 2)⁻¹)).mpr
        integrable_inv_one_add_sq
    exact hcomp.integrableOn
  have htend : Tendsto F atTop (nhds (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (tendsto_id.atTop_add tendsto_const_nhds)
  exact integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend

/-- **Example 2d'' (`sec:Examples`, eq. 248 repaired for `z > 1`)**: Exact distribution of
`V / W` on `{W > 0}` for independent Standard Cauchy entries when `1 < z`, both unnormalized
and conditioned on `W > 0`. -/
theorem ex2_cauchy_symm_ratio_gt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (cauchyMeasure 0 1) P) (hY : HasLaw Y (cauchyMeasure 0 1) P)
    {z : ℝ} (hz : 1 < z) :
    let c2 : ℝ := (4 / Real.pi ^ 2) * ∫ v in Set.Ioi (0 : ℝ), Real.arctan (2 * v) / (1 + v ^ 2)
    P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
        symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z} =
      (4 / Real.pi ^ 2) * ∫ w in Set.Ioi (0 : ℝ),
        ∫ v in (0 : ℝ)..((z - 1) * w / 4), 1 / ((1 + v ^ 2) * (1 + (w + 2 * v) ^ 2)) ∧
    P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
        symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z} /
        P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} =
      (4 / (Real.pi ^ 2 * (1 - c2))) * ∫ w in Set.Ioi (0 : ℝ),
        ∫ v in (0 : ℝ)..((z - 1) * w / 4), 1 / ((1 + v ^ 2) * (1 + (w + 2 * v) ^ 2)) := by
  dsimp only
  have hE : {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
      symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z} =
      {ω | (X ω, Y ω) ∈ {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧
        symmLimitMax p.1 p.2 / symmLimitMin p.1 p.2 ≤ z}} := rfl
  have heven : ∀ v : ℝ,
      (cauchyMeasure 0 1).real {x | (x, -v) ∈ {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧
        symmLimitMax p.1 p.2 / symmLimitMin p.1 p.2 ≤ z}} =
      (cauchyMeasure 0 1).real {x | (x, v) ∈ {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧
        symmLimitMax p.1 p.2 / symmLimitMin p.1 p.2 ≤ z}} := fun v ↦ by
    simp [symmLimitMin_apply, symmLimitMax_apply]
  have hdis : P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
      symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z} =
      (4 / Real.pi ^ 2) * ∫ w in Set.Ioi (0 : ℝ),
        ∫ v in (0 : ℝ)..((z - 1) * w / 4), 1 / ((1 + v ^ 2) * (1 + (w + 2 * v) ^ 2)) := by
    rw [hE, prob_pair_eq_integral_snd hXY hX hY (measurableSet_symm_ratio_le z),
      cauchy_integral_factor (measurableSet_symm_ratio_le z) heven]
    have h0 : NullSingletonClass (cauchyMeasure 0 1) := by
      rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]; infer_instance
    have h2d := cauchy_ratio_gt_one_2d_integrable hz
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ (z - 1) * p.1 / 4}
    have hS_meas : MeasurableSet S :=
      (measurableSet_Ioi.preimage measurable_fst).inter
        ((measurableSet_Ioi.preimage measurable_snd).inter
          (measurableSet_le measurable_snd
            ((measurable_const.mul measurable_fst).div_const 4)))
    let F : ℝ × ℝ → ℝ := fun p ↦ 1 / ((1 + p.2 ^ 2) * (1 + (p.1 + 2 * p.2) ^ 2))
    let K : ℝ × ℝ → ℝ := S.indicator F
    have hK_int : Integrable K (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (integrable_indicator_iff hS_meas).mpr h2d
    have hcongr_v : ∀ v ∈ Set.Ioi (0 : ℝ),
        (cauchyMeasure 0 1).real {x | (x, v) ∈ {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧
          symmLimitMax p.1 p.2 / symmLimitMin p.1 p.2 ≤ z}} / (1 + v ^ 2) =
        (2 / Real.pi) * ∫ w : ℝ, K (w, v) := by
      intro v hv
      have hv_pos : 0 < v := hv
      have hz1 : 0 < z - 1 := sub_pos.mpr hz
      let a : ℝ := 2 * v + 4 * v / (z - 1)
      have ha_pos : 0 < a := by positivity
      have hset : {x : ℝ | (x, v) ∈ {p : ℝ × ℝ | 0 < symmLimitMin p.1 p.2 ∧
            symmLimitMax p.1 p.2 / symmLimitMin p.1 p.2 ≤ z}} =
          Set.Iic (-a) ∪ Set.Ici a := by
        ext x
        change 0 < symmLimitMin x v ∧ symmLimitMax x v / symmLimitMin x v ≤ z ↔ _
        rw [symm_pos_and_ratio_gt_one_iff (by simpa [abs_of_pos hv_pos] using hv_pos) hz,
          abs_of_pos hv_pos]
        simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici]
        have hcond : (2 * v < |x| ∧ v ≤ (z - 1) * (|x| - 2 * v) / 4) ↔ a ≤ |x| := by
          constructor
          · rintro ⟨_, hle⟩
            have h1 : 4 * v ≤ (z - 1) * (|x| - 2 * v) := by linarith
            have h2 : 4 * v / (z - 1) ≤ |x| - 2 * v := (div_le_iff₀' hz1).mpr h1
            dsimp [a]; linarith
          · intro hle
            have ha_gt : 2 * v < a := by dsimp [a]; linarith [div_pos (by linarith : 0 < 4 * v) hz1]
            have h1 : 4 * v / (z - 1) ≤ |x| - 2 * v := by dsimp [a] at hle; linarith
            have h2 : 4 * v ≤ (z - 1) * (|x| - 2 * v) := (div_le_iff₀' hz1).mp h1
            exact ⟨lt_of_lt_of_le ha_gt hle, by linarith⟩
        rw [hcond, le_abs, or_comm, le_neg]
      have hdisj : Disjoint (Set.Iic (-a)) (Set.Ici a) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ by
          have hx1 : x ≤ -a := h1
          have hx2 : a ≤ x := h2
          linarith
      have hmeas_c : (cauchyMeasure 0 1).real (Set.Iic (-a) ∪ Set.Ici a) =
          (2 / Real.pi) * (Real.pi / 2 - Real.arctan a) := by
        rw [measureReal_union hdisj measurableSet_Ici]
        have h1 : (cauchyMeasure 0 1).real (Set.Iic (-a)) = 1 / 2 - Real.arctan a / Real.pi := by
          have hc := cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero (-a)
          rw [cdf_eq_real] at hc
          simp only [sub_zero, NNReal.coe_one, div_one, Real.arctan_neg] at hc
          rw [hc]; ring
        have h2 : (cauchyMeasure 0 1).real (Set.Ici a) = 1 / 2 - Real.arctan a / Real.pi := by
          have hae : (Set.Ici a : Set ℝ) =ᵐ[cauchyMeasure 0 1] Set.Ioi a := by
            rw [Filter.eventuallyEqSet_iff, ae_iff]
            refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton a)
            simp only [Set.mem_Ici, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hx ⊢
            by_contra hne
            exact hx ⟨fun h ↦ lt_of_le_of_ne h (Ne.symm hne), fun h ↦ h.le⟩
          rw [measureReal_congr hae]
          have hc := cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero a
          rw [cdf_eq_real] at hc
          have hcompl := measureReal_compl (measurableSet_Iic (a := a)) (μ := cauchyMeasure 0 1)
          rw [Set.compl_Iic, probReal_univ, hc] at hcompl
          simp only [sub_zero, NNReal.coe_one, div_one] at hcompl
          linarith
        rw [h1, h2]; field_simp [Real.pi_ne_zero]; ring
      have hint_w : ∫ w : ℝ, K (w, v) = (Real.pi / 2 - Real.arctan a) / (1 + v ^ 2) := by
        have hind_w : (fun w : ℝ ↦ K (w, v)) =
            (Set.Ici (4 * v / (z - 1))).indicator
              (fun w ↦ 1 / ((1 + v ^ 2) * (1 + (w + 2 * v) ^ 2))) := by
          ext w
          by_cases hw : 4 * v / (z - 1) ≤ w
          · have hw_pos : 0 < w := lt_of_lt_of_le (div_pos (by positivity) hz1) hw
            have hmem : (w, v) ∈ S := by
              refine ⟨hw_pos, hv_pos, ?_⟩
              have h1 : 4 * v ≤ (z - 1) * w := (div_le_iff₀' hz1).mp hw
              linarith
            simp [K, F, hmem, Set.mem_Ici.mpr hw]
          · have hnmem : (w, v) ∉ S := by
              rintro ⟨_, _, hle⟩
              have h1 : 4 * v ≤ (z - 1) * w := by linarith
              exact hw ((div_le_iff₀' hz1).mpr h1)
            simp [K, hnmem, hw]
        rw [hind_w, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
        have hrew : (fun w : ℝ ↦ 1 / ((1 + v ^ 2) * (1 + (w + 2 * v) ^ 2))) =
            fun w ↦ (1 + v ^ 2)⁻¹ * (1 + (w + 2 * v) ^ 2)⁻¹ := funext fun w ↦ by
          rw [one_div, mul_inv]
        rw [hrew, integral_const_mul, integral_Ioi_inv_one_add_add_sq (2 * v) (4 * v / (z - 1)),
          add_comm (4 * v / (z - 1)) (2 * v)]
        change (1 + v ^ 2)⁻¹ * (Real.pi / 2 - Real.arctan a) = _
        ring
      rw [hset, hmeas_c, hint_w]
      field_simp [Real.pi_ne_zero]
    have hsplit_v : ∫ v in Set.Ioi (0 : ℝ), (2 / Real.pi) * ∫ w : ℝ, K (w, v) =
        (2 / Real.pi) * ∫ w in Set.Ioi (0 : ℝ),
          ∫ v in (0 : ℝ)..((z - 1) * w / 4), 1 / ((1 + v ^ 2) * (1 + (w + 2 * v) ^ 2)) := by
      rw [integral_const_mul]
      congr 1
      have hpos_v : ∀ v ≤ 0, (∫ w : ℝ, K (w, v)) = 0 := fun v hv ↦ by
        have hzero : (fun w : ℝ ↦ K (w, v)) = 0 := funext fun w ↦ by
          have hnmem : (w, v) ∉ S := fun h ↦ not_lt.mpr hv h.2.1
          simp [K, hnmem]
        simp [hzero]
      have hIoi_eq : ∫ v in Set.Ioi (0 : ℝ), ∫ w : ℝ, K (w, v) =
          ∫ v : ℝ, ∫ w : ℝ, K (w, v) := by
        have hsupp : (fun v : ℝ ↦ ∫ w : ℝ, K (w, v)) =
            (Set.Ioi (0 : ℝ)).indicator (fun v : ℝ ↦ ∫ w : ℝ, K (w, v)) := by
          ext v; by_cases hv : 0 < v
          · simp [Set.mem_Ioi.mpr hv]
          · simp [Set.mem_Ioi, hv, hpos_v v (not_lt.mp hv)]
        conv_rhs => rw [hsupp]
        rw [integral_indicator measurableSet_Ioi]
      rw [hIoi_eq, integral_integral_swap (f := fun v w ↦ K (w, v)) hK_int.swap]
      have hpos_w : ∀ w ≤ 0, (∫ v : ℝ, K (w, v)) = 0 := fun w hw ↦ by
        have hzero : (fun v : ℝ ↦ K (w, v)) = 0 := funext fun v ↦ by
          have hnmem : (w, v) ∉ S := fun h ↦ not_lt.mpr hw h.1
          simp [K, hnmem]
        simp [hzero]
      have hIoi_w : ∫ w : ℝ, ∫ v : ℝ, K (w, v) =
          ∫ w in Set.Ioi (0 : ℝ), ∫ v : ℝ, K (w, v) := by
        have hsupp : (fun w : ℝ ↦ ∫ v : ℝ, K (w, v)) =
            (Set.Ioi (0 : ℝ)).indicator (fun w : ℝ ↦ ∫ v : ℝ, K (w, v)) := by
          ext w; by_cases hw : 0 < w
          · simp [Set.mem_Ioi.mpr hw]
          · simp [Set.mem_Ioi, hw, hpos_w w (not_lt.mp hw)]
        conv_lhs => rw [hsupp]
        rw [integral_indicator measurableSet_Ioi]
      rw [hIoi_w]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
      have hw_pos : 0 < w := hw
      have hind_v : (fun v : ℝ ↦ K (w, v)) =
          (Set.Ioc (0 : ℝ) ((z - 1) * w / 4)).indicator (fun v ↦ F (w, v)) := by
        ext v
        by_cases hv : v ∈ Set.Ioc (0 : ℝ) ((z - 1) * w / 4)
        · have hmem : (w, v) ∈ S := ⟨hw_pos, hv.1, hv.2⟩
          simp [K, hmem, hv]
        · have hnmem : (w, v) ∉ S := fun h ↦ hv ⟨h.2.1, h.2.2⟩
          simp [K, hnmem, hv]
      rw [hind_v, integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by positivity)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_v, hsplit_v]
    ring
  refine ⟨hdis, ?_⟩
  rw [hdis, prob_W_pos_eq_one_sub hXY hX hY, ex2_cauchy_symm_c2 hXY hX hY,
    mul_div_right_comm, div_div]

/-- **Example 2e (`sec:Examples`, item 2 with `thm:Jue04May1451`)**: Every nonzero point `x ≠ 0`
is a non-atom of `W = symmLimitMin X Y` when `X` and `Y` are independent Standard Cauchy random
variables. -/
theorem ex2_cauchy_symm_prob_W_eq_zero_of_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (cauchyMeasure 0 1) P) (hY : HasLaw Y (cauchyMeasure 0 1) P)
    {x : ℝ} (hx : x ≠ 0) :
    P {ω | symmLimitMin (X ω) (Y ω) = x} = 0 := by
  have h0 : NullSingletonClass (cauchyMeasure 0 1) := by
    rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]; infer_instance
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) ((cauchyMeasure 0 1).prod (cauchyMeasure 0 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hXY
  have hmeas : MeasurableSet {p : ℝ × ℝ | symmLimitMin p.1 p.2 = x} :=
    (measurableSet_singleton x).preimage (measurable_symmLimitMin measurable_fst measurable_snd)
  rw [hprod.measure_eq (p := fun p ↦ symmLimitMin p.1 p.2 = x) hmeas, Measure.prod_apply_symm hmeas]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  have hy0 : ∀ᵐ y ∂cauchyMeasure 0 1, y ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hy0] with y _
  have hsub : (fun u ↦ (u, y)) ⁻¹' {p : ℝ × ℝ | symmLimitMin p.1 p.2 = x} ⊆
      {2 * |y| + x, -(2 * |y| + x), 2 * |y| - x, -(2 * |y| - x)} := by
    intro u hu
    change symmLimitMin u y = x at hu
    by_cases hroot : affineRootInUnit u (2 * |y|)
    · rw [symmLimitMin_apply, affineIntervalMin_of_root hroot] at hu
      exact absurd hu.symm hx
    · rw [symmLimitMin_apply, affineIntervalMin_of_not_root hroot, affineAbsMin_apply] at hu
      rcases min_cases |u - 2 * abs y| |u + 2 * abs y| with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq] at hu
        rcases abs_eq (by linarith [abs_nonneg (u - 2 * |y|)] : 0 ≤ x) |>.mp hu with h | h
        · simp [show u = 2 * |y| + x by linarith]
        · simp [show u = 2 * |y| - x by linarith]
      · rw [heq] at hu
        rcases abs_eq (by linarith [abs_nonneg (u + 2 * |y|)] : 0 ≤ x) |>.mp hu with h | h
        · simp [show u = -(2 * |y| - x) by linarith]
        · simp [show u = -(2 * |y| + x) by linarith]
  have hfin : ({2 * |y| + x, -(2 * |y| + x), 2 * |y| - x, -(2 * |y| - x)} : Set ℝ).Finite := by
    simp
  exact measure_mono_null hsub (hfin.measure_zero _)

/-- **Example 2f (`sec:Examples`, item 2 with `thm:Jue04May1451`)**: Asymptotic joint CDF
convergence of `(σ_min(T_n^{(3)}), σ_max(T_n^{(3)}))` for independent Standard Cauchy entries at
any `(x, y)` with `x ≠ 0`. -/
theorem ex2_cauchy_symm_tendsto_jointCDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (cauchyMeasure 0 1) P) (hY : HasLaw Y (cauchyMeasure 0 1) P)
    (hmX : Measurable X) (hmY : Measurable Y) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    Tendsto
      (fun n ↦ P.real {ω |
        minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ x ∧
        maxSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ y})
      atTop
      (nhds (P.real {ω | symmLimitMax (X ω) (Y ω) ≤ y} -
        P.real {ω | x < 0 ∧ 0 ≤ symmLimitMax (X ω) (Y ω) ∧ symmLimitMax (X ω) (Y ω) ≤ y ∧
          Y ω ≠ 0 ∧ -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2} -
        P.real {ω | x < affineAbsMin (X ω) (2 * |Y ω|) ∧
          affineAbsMin (X ω) (2 * |Y ω|) ≤ symmLimitMax (X ω) (Y ω) ∧
          symmLimitMax (X ω) (Y ω) ≤ y ∧
          ¬(Y ω ≠ 0 ∧ -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2)})) :=
  tendsto_jointCDF_symmTridiagToeplitz P hmX hmY (ex2_cauchy_symm_prob_W_eq_zero_of_ne hXY hX hY hx)

/-- **Example 2g (`sec:Examples`, item 2)**: For every finite `n ≥ 1`, a symmetric tridiagonal
Toeplitz matrix with independent Standard Cauchy entries is almost surely invertible
(`P(σ_min(T_n^{(3)}) = 0) = 0`). -/
theorem ex2_cauchy_symm_finite_n_singular_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (cauchyMeasure 0 1) P) (hY : HasLaw Y (cauchyMeasure 0 1) P)
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) = 0} = 0 := by
  have h0 : NullSingletonClass (cauchyMeasure 0 1) := by
    rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]; infer_instance
  exact prob_symmTridiagToeplitz_singular_eq_zero_of_indepFun hXY hX.aemeasurable
    hY.aemeasurable (fun r ↦
      (hX.measure_eq (p := (· = r)) (measurableSet_singleton r)).trans (measure_singleton r)) hn

/-- **Example 2h (`sec:Examples`, lines 94 & 241, disproof of asymptotic limit)**: Because exact
finite-`n` singularity has probability `0` for every `n ≥ 1` while `c_2 = P(W = 0) > 1 / 2 > 0`,
`P(σ_min(T_n^{(3)}) = 0)` does not converge to `c_2` as `n → ∞`. -/
theorem ex2_cauchy_symm_not_tendsto_prob_min_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (cauchyMeasure 0 1) P) (hY : HasLaw Y (cauchyMeasure 0 1) P) :
    ¬ Tendsto (fun n ↦ P.real {ω |
      minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) = 0})
      atTop (nhds (P.real {ω | symmLimitMin (X ω) (Y ω) = 0})) := by
  intro ht
  have hzero : Tendsto (fun n ↦ P.real {ω |
      minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) = 0}) atTop (nhds 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
      (ex2_cauchy_symm_finite_n_singular_zero hXY hX hY hn).symm⟩)
  linarith [tendsto_nhds_unique ht hzero, (ex2_cauchy_symm_c2_bounds hXY hX hY).1]

/-- Non-vacuity witness on `Ω := ℝ × ℝ`, `P := (cauchyMeasure 0 1).prod (cauchyMeasure 0 1)`,
`X := Prod.fst`, `Y := Prod.snd` jointly satisfying all hypotheses of Example 2, non-trivial
singularity probability `1 / 2 < P(W = 0) < 1`, positive `P(W > 0)`, and non-atomicity
`P(W = 1) = 0`. -/
theorem ex2_cauchy_symm_nonvacuity :
    let P : Measure (ℝ × ℝ) := (cauchyMeasure 0 1).prod (cauchyMeasure 0 1)
    let X : ℝ × ℝ → ℝ := Prod.fst
    let Y : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧
      Measurable X ∧
      Measurable Y ∧
      IndepFun X Y P ∧
      HasLaw X (cauchyMeasure 0 1) P ∧
      HasLaw Y (cauchyMeasure 0 1) P ∧
      (1 / 2 < P.real {ω | symmLimitMin (X ω) (Y ω) = 0} ∧
        P.real {ω | symmLimitMin (X ω) (Y ω) = 0} < 1) ∧
      0 < P.real {ω | 0 < symmLimitMin (X ω) (Y ω)} ∧
      P {ω | symmLimitMin (X ω) (Y ω) = 1} = 0 := by
  dsimp only
  have hP : IsProbabilityMeasure ((cauchyMeasure 0 1).prod (cauchyMeasure 0 1)) := inferInstance
  have hmX : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
  have hmY : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
  have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (cauchyMeasure 0 1)
      ((cauchyMeasure 0 1).prod (cauchyMeasure 0 1)) :=
    (measurePreserving_fst (μ := cauchyMeasure 0 1) (ν := cauchyMeasure 0 1)).hasLaw
  have hY : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (cauchyMeasure 0 1)
      ((cauchyMeasure 0 1).prod (cauchyMeasure 0 1)) :=
    (measurePreserving_snd (μ := cauchyMeasure 0 1) (ν := cauchyMeasure 0 1)).hasLaw
  have hXY : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd
      ((cauchyMeasure 0 1).prod (cauchyMeasure 0 1)) :=
    indepFun_prod measurable_id measurable_id
  exact ⟨hP, hmX, hmY, hXY, hX, hY,
    ex2_cauchy_symm_c2_bounds hXY hX hY,
    (ex2_cauchy_symm_prob_W_pos hXY hX hY).2,
    ex2_cauchy_symm_prob_W_eq_zero_of_ne hXY hX hY one_ne_zero⟩

end

end

end Papers.arxiv_2305_11971
