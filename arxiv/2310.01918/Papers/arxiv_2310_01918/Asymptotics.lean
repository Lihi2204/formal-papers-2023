module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiming Jiang, Johann A. Gagnon-Bartsch,
   Terence P. Speed, "Building A Theoretical Foundation for Combining Negative Controls and
   Replicates", arXiv:2310.01918 (v2), https://arxiv.org/abs/2310.01918. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.SpikedSampleCovariance.OperatorNormBounds

/-!
# Asymptotic Stochastic Order Calculus and Column-Sample Second-Moment Bounds

Filter-asymptotic probabilistic convergence (`WithProbTendstoOne`), big-O in probability
(`IsBigOInProb`), little-o in probability (`IsLittleOInProb`), their algebraic closure and Markov /
second-moment bridges, and columnwise i.i.d. second-moment LLN and spectral-norm bounds for
finite-fourth-moment factor loadings `α`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_01918

/-! ### 1. Events With Probability Tending to One -/

section WithProbTendstoOne

variable {ι : Type*} {Ω : ι → Type*}

/-- An event family `E k` holds with probability tending to `1` along a filter `l` when the
failure probabilities `(μ k).real {ω | ¬ E k ω}` converge to `0` along `l`. -/
def WithProbTendstoOne [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) (l : Filter ι) (E : ∀ k, Ω k → Prop) : Prop :=
  Tendsto (fun k ↦ (μ k).real {ω | ¬ E k ω}) l (𝓝 0)

theorem withProbTendstoOne_def [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) (l : Filter ι) (E : ∀ k, Ω k → Prop) :
    WithProbTendstoOne μ l E ↔ Tendsto (fun k ↦ (μ k).real {ω | ¬ E k ω}) l (𝓝 0) :=
  Iff.rfl

variable [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {l : Filter ι}
  {P Q : ∀ k, Ω k → Prop}

theorem WithProbTendstoOne.mono [∀ k, IsFiniteMeasure (μ k)] (hP : WithProbTendstoOne μ l P)
    (himp : ∀ᶠ k in l, ∀ ω, P k ω → Q k ω) : WithProbTendstoOne μ l Q := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hP
  filter_upwards [himp] with k hk
  exact measureReal_mono fun ω hω hpk ↦ hω (hk ω hpk)

theorem WithProbTendstoOne.eventually_forall (h : ∀ᶠ k in l, ∀ ω, P k ω) :
    WithProbTendstoOne μ l P := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with k hk
  have hempty : {ω | ¬ P k ω} = ∅ := by ext ω; simp [hk ω]
  simp [hempty]

theorem WithProbTendstoOne.and [∀ k, IsFiniteMeasure (μ k)]
    (hP : WithProbTendstoOne μ l P) (hQ : WithProbTendstoOne μ l Q) :
    WithProbTendstoOne μ l (fun k ω ↦ P k ω ∧ Q k ω) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using hP.add hQ)
  refine Eventually.of_forall fun k ↦ ?_
  have hsub : {ω | ¬ (P k ω ∧ Q k ω)} ⊆ {ω | ¬ P k ω} ∪ {ω | ¬ Q k ω} := fun ω hω ↦ by
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hmem
    exact hω hmem
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

theorem WithProbTendstoOne.finset_all [∀ k, IsFiniteMeasure (μ k)] {α : Type*}
    (s : Finset α) {E : α → ∀ k, Ω k → Prop} (hE : ∀ a ∈ s, WithProbTendstoOne μ l (E a)) :
    WithProbTendstoOne μ l (fun k ω ↦ ∀ a ∈ s, E a k ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact WithProbTendstoOne.eventually_forall
      (Eventually.of_forall fun _ _ _ ha ↦ by simp at ha)
  | @insert a s has ih =>
    have ha : WithProbTendstoOne μ l (E a) := hE a (Finset.mem_insert_self a s)
    have hs : WithProbTendstoOne μ l (fun k ω ↦ ∀ b ∈ s, E b k ω) :=
      ih fun b hb ↦ hE b (Finset.mem_insert_of_mem hb)
    exact (ha.and hs).mono (Eventually.of_forall fun k ω ⟨h1, h2⟩ b hb ↦ by
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact h1
      · exact h2 b hbs)

theorem WithProbTendstoOne.fintype_all [∀ k, IsFiniteMeasure (μ k)] {α : Type*} [Finite α]
    {E : α → ∀ k, Ω k → Prop} (hE : ∀ a, WithProbTendstoOne μ l (E a)) :
    WithProbTendstoOne μ l (fun k ω ↦ ∀ a, E a k ω) := by
  let _ : Fintype α := Fintype.ofFinite α
  exact (WithProbTendstoOne.finset_all Finset.univ fun a _ ↦ hE a).mono
    (Eventually.of_forall fun _ _ h a ↦ h a (Finset.mem_univ a))

/-- Without assuming measurability of `{ω | P k ω}`, `WithProbTendstoOne` implies
`(μ k).real {ω | P k ω} → 1` along `l` on probability spaces via outer-measure subadditivity. -/
theorem WithProbTendstoOne.tendsto_measureReal_one [∀ k, IsProbabilityMeasure (μ k)]
    (hP : WithProbTendstoOne μ l P) :
    Tendsto (fun k ↦ (μ k).real {ω | P k ω}) l (𝓝 1) := by
  have hlow : Tendsto (fun k ↦ 1 - (μ k).real {ω | ¬ P k ω}) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hP
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
  · have huniv : ({ω | P k ω} ∪ {ω | ¬ P k ω} : Set (Ω k)) = Set.univ := by
      ext ω; simp [em]
    have h1 : (1 : ℝ) ≤ (μ k).real {ω | P k ω} + (μ k).real {ω | ¬ P k ω} := by
      calc (1 : ℝ) = (μ k).real Set.univ := by simp
        _ = (μ k).real ({ω | P k ω} ∪ {ω | ¬ P k ω}) := by rw [huniv]
        _ ≤ (μ k).real {ω | P k ω} + (μ k).real {ω | ¬ P k ω} := measureReal_union_le _ _
    linarith
  · exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)

end WithProbTendstoOne

/-! ### 2. Filter-Asymptotic `O_P` and `o_P` Calculus -/

section AsymptoticOrder

variable {ι : Type*} {Ω : ι → Type*}

/-- Asymptotic stochastic boundedness `X = O_P(r)` along a filter `l`. -/
def IsBigOInProb [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) (l : Filter ι) (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in l, (μ k).real {ω | M * |r k| < |X k ω|} ≤ ε

/-- Asymptotic convergence to zero in probability relative to `r`, `X = o_P(r)`, along `l`. -/
def IsLittleOInProb [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) (l : Filter ι) (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun k ↦ (μ k).real {ω | δ * |r k| < |X k ω|}) l (𝓝 0)

theorem isBigOInProb_def [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) (l : Filter ι) (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) :
    IsBigOInProb μ l X r ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in l, (μ k).real {ω | M * |r k| < |X k ω|} ≤ ε :=
  Iff.rfl

theorem isLittleOInProb_def [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) (l : Filter ι) (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) :
    IsLittleOInProb μ l X r ↔
      ∀ δ : ℝ, 0 < δ → Tendsto (fun k ↦ (μ k).real {ω | δ * |r k| < |X k ω|}) l (𝓝 0) :=
  Iff.rfl

@[simp]
theorem isBigOInProb_iff_abs [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) (l : Filter ι) (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) :
    IsBigOInProb μ l (fun k ω ↦ |X k ω|) (fun k ↦ |r k|) ↔ IsBigOInProb μ l X r := by
  simp [IsBigOInProb]

@[simp]
theorem isLittleOInProb_iff_abs [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) (l : Filter ι) (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) :
    IsLittleOInProb μ l (fun k ω ↦ |X k ω|) (fun k ↦ |r k|) ↔ IsLittleOInProb μ l X r := by
  simp [IsLittleOInProb]

variable [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {l : Filter ι}
  {X Y : ∀ k, Ω k → ℝ} {r s : ι → ℝ}

theorem isBigOInProb_of_uniform (h : ProbabilityTheory.IsBigOInProbability μ X r) :
    IsBigOInProb μ l X r := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := h ε hε
  exact ⟨M, hM, Eventually.of_forall htail⟩

theorem isBigOInProb_of_tail_le [∀ k, IsFiniteMeasure (μ k)]
    (h : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ k in l, (μ k).real {ω | M * |r k| ≤ |X k ω|} ≤ ε) :
    IsBigOInProb μ l X r := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := h ε hε
  refine ⟨M, hM, ?_⟩
  filter_upwards [htail] with k hk
  exact (measureReal_mono fun _ hω ↦ le_of_lt (show M * |r k| < |X k _| from hω)).trans hk

theorem isBigOInProb_of_le_const {C : ℝ} (h : ∀ᶠ k in l, ∀ ω, |X k ω| ≤ C * |r k|) :
    IsBigOInProb μ l X r := fun ε hε ↦ by
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  filter_upwards [h] with k hk
  have hempty : {ω | (max C 0 + 1) * |r k| < |X k ω|} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact (hk ω).trans (mul_le_mul_of_nonneg_right ((le_max_left C 0).trans (by linarith))
      (abs_nonneg _))
  simp [hempty, hε.le]

theorem isBigOInProb_of_ae_le_const {C : ℝ}
    (h : ∀ᶠ k in l, ∀ᵐ ω ∂(μ k), |X k ω| ≤ C * |r k|) : IsBigOInProb μ l X r := fun ε hε ↦ by
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  filter_upwards [h] with k hk
  have hnull : (μ k) {ω | (max C 0 + 1) * |r k| < |X k ω|} = 0 :=
    measure_mono_null (fun ω hω ↦ not_le_of_gt <| lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right ((le_max_left C 0).trans (by linarith)) (abs_nonneg _))
      (show (max C 0 + 1) * |r k| < |X k ω| from hω)) (ae_iff.mp hk)
  simp [Measure.real, hnull, hε.le]

theorem IsBigOInProb.mono [∀ k, IsFiniteMeasure (μ k)] {C : ℝ}
    (hX : IsBigOInProb μ l X r) (hrs : ∀ᶠ k in l, |r k| ≤ C * |s k|) :
    IsBigOInProb μ l X s := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := hX ε hε
  refine ⟨M * max C 1, mul_pos hM (lt_of_lt_of_le zero_lt_one (le_max_right C 1)), ?_⟩
  filter_upwards [htail, hrs] with k hk hle
  refine (measureReal_mono fun ω hω ↦ lt_of_le_of_lt ?_
    (show M * max C 1 * |s k| < |X k ω| from hω)).trans hk
  calc M * |r k| ≤ M * (C * |s k|) := by gcongr
    _ ≤ M * (max C 1 * |s k|) := by gcongr; exact le_max_left C 1
    _ = M * max C 1 * |s k| := by ring

theorem IsBigOInProb.mono_le [∀ k, IsFiniteMeasure (μ k)] {C : ℝ}
    (hX : IsBigOInProb μ l X r) (hYX : ∀ᶠ k in l, ∀ ω, |Y k ω| ≤ C * |X k ω|) :
    IsBigOInProb μ l Y r := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := hX ε hε
  refine ⟨max C 1 * M, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right C 1)) hM, ?_⟩
  filter_upwards [htail, hYX] with k hk hle
  refine (measureReal_mono fun ω hω ↦ ?_).trans hk
  have h1 : (max C 1 * M) * |r k| < max C 1 * |X k ω| :=
    lt_of_lt_of_le hω ((hle ω).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg _)))
  exact lt_of_mul_lt_mul_left (by linarith) (by positivity : (0 : ℝ) ≤ max C 1)

theorem IsBigOInProb.congr_withProb [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsBigOInProb μ l X r)
    (heq : WithProbTendstoOne μ l (fun k ω ↦ Y k ω = X k ω)) :
    IsBigOInProb μ l Y r := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := hX (ε / 2) (half_pos hε)
  refine ⟨M, hM, ?_⟩
  have hsmall := heq.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [htail, hsmall] with k hk hbad
  have hsub : {ω | M * |r k| < |Y k ω|} ⊆
      {ω | M * |r k| < |X k ω|} ∪ {ω | ¬ (Y k ω = X k ω)} := fun ω hω ↦ by
    by_cases hyx : Y k ω = X k ω
    · exact Or.inl (by simpa [hyx] using hω)
    · exact Or.inr hyx
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

theorem IsBigOInProb.neg (hX : IsBigOInProb μ l X r) :
    IsBigOInProb μ l (fun k ω ↦ -X k ω) r := by
  simpa [IsBigOInProb] using hX

theorem IsBigOInProb.add [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsBigOInProb μ l X r) (hY : IsBigOInProb μ l Y r) :
    IsBigOInProb μ l (fun k ω ↦ X k ω + Y k ω) r := fun ε hε ↦ by
  obtain ⟨M₁, hM₁, htail₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, htail₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, ?_⟩
  filter_upwards [htail₁, htail₂] with k hk₁ hk₂
  have hsub : {ω | (M₁ + M₂) * |r k| < |X k ω + Y k ω|} ⊆
      {ω | M₁ * |r k| < |X k ω|} ∪ {ω | M₂ * |r k| < |Y k ω|} := fun ω hω ↦ by
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    linarith [abs_add_le (X k ω) (Y k ω), show (M₁ + M₂) * |r k| < |X k ω + Y k ω| from hω]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

theorem IsBigOInProb.sub [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsBigOInProb μ l X r) (hY : IsBigOInProb μ l Y r) :
    IsBigOInProb μ l (fun k ω ↦ X k ω - Y k ω) r := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

theorem IsBigOInProb.smul (c : ℝ) (hX : IsBigOInProb μ l X r) :
    IsBigOInProb μ l (fun k ω ↦ c * X k ω) r := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact isBigOInProb_of_le_const (C := 0) (Eventually.of_forall fun _ _ ↦ by simp)
  · intro ε hε
    obtain ⟨M, hM, htail⟩ := hX ε hε
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine ⟨|c| * M, mul_pos hc_pos hM, ?_⟩
    filter_upwards [htail] with k hk
    rw [show {ω | |c| * M * |r k| < |c * X k ω|} = {ω | M * |r k| < |X k ω|} by
      ext ω; simp only [mem_ofPred_eq, abs_mul, mul_assoc]; exact mul_lt_mul_iff_right₀ hc_pos]
    exact hk

theorem IsBigOInProb.mul [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsBigOInProb μ l X r) (hY : IsBigOInProb μ l Y s) :
    IsBigOInProb μ l (fun k ω ↦ X k ω * Y k ω) (fun k ↦ r k * s k) := fun ε hε ↦ by
  obtain ⟨M₁, hM₁, htail₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, htail₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, ?_⟩
  filter_upwards [htail₁, htail₂] with k hk₁ hk₂
  have hsub : {ω | M₁ * M₂ * |r k * s k| < |X k ω * Y k ω|} ⊆
      {ω | M₁ * |r k| < |X k ω|} ∪ {ω | M₂ * |s k| < |Y k ω|} := fun ω hω ↦ by
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    have hprod := mul_le_mul hmem.1 hmem.2 (abs_nonneg _) (mul_nonneg hM₁.le (abs_nonneg _))
    have hlt : (M₁ * |r k|) * (M₂ * |s k|) < |X k ω| * |Y k ω| := by
      simpa only [abs_mul, mul_assoc, mul_left_comm] using
        (show M₁ * M₂ * |r k * s k| < |X k ω * Y k ω| from hω)
    linarith
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

theorem IsBigOInProb.pow [∀ k, IsFiniteMeasure (μ k)] (hX : IsBigOInProb μ l X r) :
    ∀ m : ℕ, IsBigOInProb μ l (fun k ω ↦ (X k ω) ^ m) (fun k ↦ (r k) ^ m)
  | 0 => isBigOInProb_of_le_const (C := 1) (Eventually.of_forall fun _ _ ↦ by simp)
  | m + 1 => by
    simpa [pow_succ] using (IsBigOInProb.pow hX m).mul hX

/-- Markov / second-moment bridge on arbitrary dominating integrable majorants `g`: does not
require measurability of `X`. -/
theorem isBigOInProb_of_sq_le_integrable [∀ k, IsFiniteMeasure (μ k)] {C : ℝ}
    {g : ∀ k, Ω k → ℝ}
    (hg_nonneg : ∀ᶠ k in l, ∀ ω, 0 ≤ g k ω)
    (h_dom : ∀ᶠ k in l, ∀ ω, (X k ω) ^ 2 ≤ g k ω)
    (h_int : ∀ᶠ k in l, Integrable (g k) (μ k))
    (h_bound : ∀ᶠ k in l, ∫ ω, g k ω ∂(μ k) ≤ C * (r k) ^ 2) :
    IsBigOInProb μ l X r := fun ε hε ↦ by
  let C₀ : ℝ := max C 0
  let M : ℝ := Real.sqrt (C₀ / ε) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  refine ⟨M, hM, ?_⟩
  filter_upwards [hg_nonneg, h_dom, h_int, h_bound] with k hgnn hdom hint hbd
  rcases eq_or_ne (r k) 0 with hr0 | hr_ne
  · have hint0 : ∫ ω, g k ω ∂(μ k) = 0 :=
      le_antisymm (by simpa [hr0] using hbd) (integral_nonneg hgnn)
    have hae : ∀ᵐ ω ∂(μ k), g k ω = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hgnn) hint).mp hint0
    have hnull : (μ k) {ω | M * |r k| < |X k ω|} = 0 :=
      measure_mono_null (fun ω hω ↦ by
        have hpos : 0 < (X k ω) ^ 2 :=
          sq_pos_iff.mpr (abs_pos.mp (by simpa [hr0] using hω))
        have hlt : 0 < g k ω := hpos.trans_le (hdom ω)
        exact hlt.ne') (ae_iff.mp hae)
    simp [Measure.real, hnull, hε.le]
  · set c : ℝ := (M * |r k|) ^ 2
    have hc : 0 < c := pow_pos (mul_pos hM (abs_pos.mpr hr_ne)) 2
    have hfin : (μ k) {ω | c ≤ g k ω} ≠ ∞ := measure_ne_top _ _
    have hsub : {ω | M * |r k| < |X k ω|} ⊆ {ω | c ≤ g k ω} := fun ω hω ↦ by
      have hsq : c ≤ (X k ω) ^ 2 := by
        simpa [c, sq_abs] using pow_le_pow_left₀ (by positivity)
          (le_of_lt (show M * |r k| < |X k ω| from hω)) 2
      exact hsq.trans (hdom ω)
    have h1 : c * (μ k).real {ω | M * |r k| < |X k ω|} ≤ C₀ * (r k) ^ 2 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) hc.le).trans
        ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hgnn) hint c).trans
          (hbd.trans (by gcongr; exact le_max_left C 0)))
    have hM2 : C₀ ≤ M ^ 2 * ε := (div_le_iff₀ hε).mp <|
      (Real.sq_sqrt (div_nonneg (le_max_right C 0) hε.le)).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2)
    have hC₀_le : C₀ * (r k) ^ 2 ≤ ε * c :=
      (mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)).trans_eq
        (by simp [c, mul_pow, sq_abs]; ring)
    exact le_of_mul_le_mul_left (by linarith) hc

theorem isBigOInProb_of_second_moment_le [∀ k, IsFiniteMeasure (μ k)] {C : ℝ}
    (h_int : ∀ᶠ k in l, Integrable (fun ω ↦ (X k ω) ^ 2) (μ k))
    (h_bound : ∀ᶠ k in l, ∫ ω, (X k ω) ^ 2 ∂(μ k) ≤ C * (r k) ^ 2) :
    IsBigOInProb μ l X r :=
  isBigOInProb_of_sq_le_integrable (g := fun k ω ↦ (X k ω) ^ 2)
    (Eventually.of_forall fun _ _ ↦ sq_nonneg _) (Eventually.of_forall fun _ _ ↦ le_rfl)
    h_int h_bound

theorem isLittleOInProb_of_le_const_mul {c : ι → ℝ}
    (h : ∀ᶠ k in l, ∀ ω, |X k ω| ≤ c k * |r k|) (hc : Tendsto c l (𝓝 0)) :
    IsLittleOInProb μ l X r := fun δ hδ ↦ by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h, hc.eventually (Metric.ball_mem_nhds 0 hδ)] with k hk hck
  have hck_lt : c k < δ := (le_abs_self (c k)).trans_lt (by simpa [Real.dist_eq] using hck)
  have hempty : {ω | δ * |r k| < |X k ω|} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact (hk ω).trans (mul_le_mul_of_nonneg_right hck_lt.le (abs_nonneg _))
  simp [hempty]

theorem IsLittleOInProb.to_isBigOInProb (hX : IsLittleOInProb μ l X r) :
    IsBigOInProb μ l X r := fun _ε hε ↦
  ⟨1, zero_lt_one, ((hX 1 zero_lt_one).eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le⟩

theorem IsLittleOInProb.withProbTendstoOne_le (hX : IsLittleOInProb μ l X r)
    {δ : ℝ} (hδ : 0 < δ) :
    WithProbTendstoOne μ l (fun k ω ↦ |X k ω| ≤ δ * |r k|) := by
  simpa only [WithProbTendstoOne, not_le] using hX δ hδ

theorem IsBigOInProb.mul_tendsto_zero [∀ k, IsFiniteMeasure (μ k)] {a : ι → ℝ}
    (hX : IsBigOInProb μ l X (fun k ↦ a k * r k)) (ha : Tendsto a l (𝓝 0)) :
    IsLittleOInProb μ l X r := fun δ hδ ↦ by
  refine tendsto_nhds.mpr fun U hU h0U ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  obtain ⟨M, hM, htail⟩ := hX (ε / 2) (half_pos hε)
  have ha_ev : ∀ᶠ k in l, |a k| < δ / M := by
    filter_upwards [ha.eventually (Metric.ball_mem_nhds 0 (div_pos hδ hM))] with k hk
    simpa [Real.dist_eq] using hk
  filter_upwards [htail, ha_ev] with k hk hak
  apply hball
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | δ * |r k| < |X k ω|} ⊆ {ω | M * |a k * r k| < |X k ω|} := fun ω hω ↦ by
    have h1 : M * |a k * r k| ≤ δ * |r k| := by
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_of_lt ((lt_div_iff₀' hM).mp hak)) (abs_nonneg _)
    exact h1.trans_lt hω
  exact ((measureReal_mono hsub).trans hk).trans_lt (half_lt_self hε)

theorem IsLittleOInProb.mono [∀ k, IsFiniteMeasure (μ k)] {C : ℝ}
    (hX : IsLittleOInProb μ l X r) (hrs : ∀ᶠ k in l, |r k| ≤ C * |s k|) :
    IsLittleOInProb μ l X s := fun δ hδ ↦ by
  set C₀ : ℝ := max C 1
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (hX (δ / C₀) (div_pos hδ hC₀))
  filter_upwards [hrs] with k hle
  refine measureReal_mono fun ω hω ↦ lt_of_le_of_lt ?_ (show δ * |s k| < |X k ω| from hω)
  calc (δ / C₀) * |r k| ≤ (δ / C₀) * (C * |s k|) := by gcongr
    _ ≤ (δ / C₀) * (C₀ * |s k|) := by gcongr; exact le_max_left C 1
    _ = δ * |s k| := by field_simp [hC₀.ne']

theorem IsLittleOInProb.mono_le [∀ k, IsFiniteMeasure (μ k)] {C : ℝ}
    (hX : IsLittleOInProb μ l X r) (hYX : ∀ᶠ k in l, ∀ ω, |Y k ω| ≤ C * |X k ω|) :
    IsLittleOInProb μ l Y r := fun δ hδ ↦ by
  set C₀ : ℝ := max C 1
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (hX (δ / C₀) (div_pos hδ hC₀))
  filter_upwards [hYX] with k hk
  refine measureReal_mono fun ω hω ↦ ?_
  have h1 : δ * |r k| < C₀ * |X k ω| :=
    lt_of_lt_of_le (show δ * |r k| < |Y k ω| from hω)
      ((hk ω).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg _)))
  change (δ / C₀) * |r k| < |X k ω|
  rw [div_mul_eq_mul_div, div_lt_iff₀ hC₀]
  linarith

theorem IsLittleOInProb.congr_withProb [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsLittleOInProb μ l X r)
    (heq : WithProbTendstoOne μ l (fun k ω ↦ Y k ω = X k ω)) :
    IsLittleOInProb μ l Y r := fun δ hδ ↦ by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using (hX δ hδ).add heq)
  refine Eventually.of_forall fun k ↦ ?_
  have hsub : {ω | δ * |r k| < |Y k ω|} ⊆
      {ω | δ * |r k| < |X k ω|} ∪ {ω | ¬ (Y k ω = X k ω)} := fun ω hω ↦ by
    by_cases hyx : Y k ω = X k ω
    · exact Or.inl (by simpa [hyx] using hω)
    · exact Or.inr hyx
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

theorem IsLittleOInProb.neg (hX : IsLittleOInProb μ l X r) :
    IsLittleOInProb μ l (fun k ω ↦ -X k ω) r := by
  simpa [IsLittleOInProb] using hX

theorem IsLittleOInProb.add [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsLittleOInProb μ l X r) (hY : IsLittleOInProb μ l Y r) :
    IsLittleOInProb μ l (fun k ω ↦ X k ω + Y k ω) r := fun δ hδ ↦ by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using (hX (δ / 2) (half_pos hδ)).add (hY (δ / 2) (half_pos hδ)))
  refine Eventually.of_forall fun k ↦ ?_
  have hsub : {ω | δ * |r k| < |X k ω + Y k ω|} ⊆
      {ω | (δ / 2) * |r k| < |X k ω|} ∪ {ω | (δ / 2) * |r k| < |Y k ω|} := fun ω hω ↦ by
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    linarith [abs_add_le (X k ω) (Y k ω), show δ * |r k| < |X k ω + Y k ω| from hω]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

theorem IsLittleOInProb.sub [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsLittleOInProb μ l X r) (hY : IsLittleOInProb μ l Y r) :
    IsLittleOInProb μ l (fun k ω ↦ X k ω - Y k ω) r := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

theorem IsLittleOInProb.smul (c : ℝ) (hX : IsLittleOInProb μ l X r) :
    IsLittleOInProb μ l (fun k ω ↦ c * X k ω) r := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact isLittleOInProb_of_le_const_mul (c := fun _ ↦ 0)
      (Eventually.of_forall fun _ _ ↦ by simp) tendsto_const_nhds
  · intro δ hδ
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    have heq : ∀ k, {ω | δ * |r k| < |c * X k ω|} = {ω | (δ / |c|) * |r k| < |X k ω|} := fun k ↦ by
      ext ω
      simp only [mem_ofPred_eq, abs_mul]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hc_pos, mul_comm (|X k ω|) (|c|)]
    simp_rw [heq]
    exact hX (δ / |c|) (div_pos hδ hc_pos)

theorem IsLittleOInProb.mul_isBigOInProb [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsLittleOInProb μ l X r) (hY : IsBigOInProb μ l Y s) :
    IsLittleOInProb μ l (fun k ω ↦ X k ω * Y k ω) (fun k ↦ r k * s k) := fun δ hδ ↦ by
  refine tendsto_nhds.mpr fun U hU h0U ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  obtain ⟨M, hM, htail⟩ := hY (ε / 3) (by positivity)
  have hX_ev :=
    (hX (δ / M) (div_pos hδ hM)).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))
  filter_upwards [htail, hX_ev] with k hk_big hk_small
  apply hball
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | δ * |r k * s k| < |X k ω * Y k ω|} ⊆
      {ω | (δ / M) * |r k| < |X k ω|} ∪ {ω | M * |s k| < |Y k ω|} := fun ω hω ↦ by
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    have hprod := mul_le_mul hmem.1 hmem.2 (abs_nonneg _) (by positivity)
    have hlt : ((δ / M) * |r k|) * (M * |s k|) < |X k ω| * |Y k ω| := by
      have hrw : (δ / M * |r k|) * (M * |s k|) = δ * |r k * s k| := by
        rw [abs_mul]; field_simp [hM.ne']
      rw [hrw]
      simpa only [abs_mul] using (show δ * |r k * s k| < |X k ω * Y k ω| from hω)
    linarith
  have hm := (measureReal_mono (μ := μ k) hsub (measure_ne_top (μ k) _)).trans
    (measureReal_union_le _ _)
  linarith

theorem IsBigOInProb.mul_isLittleOInProb [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsBigOInProb μ l X r) (hY : IsLittleOInProb μ l Y s) :
    IsLittleOInProb μ l (fun k ω ↦ X k ω * Y k ω) (fun k ↦ r k * s k) := by
  simpa only [mul_comm (X _ _) (Y _ _), mul_comm (r _) (s _)] using hY.mul_isBigOInProb hX

theorem IsLittleOInProb.mul [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsLittleOInProb μ l X r) (hY : IsLittleOInProb μ l Y s) :
    IsLittleOInProb μ l (fun k ω ↦ X k ω * Y k ω) (fun k ↦ r k * s k) :=
  hX.mul_isBigOInProb hY.to_isBigOInProb

theorem IsLittleOInProb.pow [∀ k, IsFiniteMeasure (μ k)] (hX : IsLittleOInProb μ l X r) :
    ∀ m : ℕ, 1 ≤ m → IsLittleOInProb μ l (fun k ω ↦ (X k ω) ^ m) (fun k ↦ (r k) ^ m)
  | 0, hm => by omega
  | 1, _ => by simpa using hX
  | m + 2, _ => by
    simpa [pow_succ] using (IsLittleOInProb.pow hX (m + 1) (by omega)).mul hX

end AsymptoticOrder

/-! ### 3. Columnwise Independent Fourth-Moment Factor Loadings `α` -/

section ColumnFactorBounds

/-- Columnwise independent mean-zero random matrices `α : Ω → Matrix (Fin d) (Fin n) ℝ` with
common column covariance `Sigma` and finite fourth moment bounded uniformly by `M₄`. -/
def IsZeroMeanCovFourthMomentCols {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (α : Ω → Matrix (Fin d) (Fin n) ℝ) (μ : Measure Ω)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (M₄ : ℝ) : Prop :=
  iIndepFun (fun j : Fin n ↦ fun ω (i : Fin d) ↦ α ω i j) μ ∧
  (∀ i j, Integrable (fun ω ↦ α ω i j) μ) ∧
  (∀ i j, ∫ ω, α ω i j ∂μ = 0) ∧
  (∀ i₁ i₂ j, ∫ ω, α ω i₁ j * α ω i₂ j ∂μ = Sigma i₁ i₂) ∧
  (∀ i j, Integrable (fun ω ↦ (α ω i j) ^ 4) μ) ∧
  (∀ i j, ∫ ω, (α ω i j) ^ 4 ∂μ ≤ M₄)

theorem isZeroMeanCovFourthMomentCols_iff {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (α : Ω → Matrix (Fin d) (Fin n) ℝ) (μ : Measure Ω)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (M₄ : ℝ) :
    IsZeroMeanCovFourthMomentCols α μ Sigma M₄ ↔
      iIndepFun (fun j : Fin n ↦ fun ω (i : Fin d) ↦ α ω i j) μ ∧
      (∀ i j, Integrable (fun ω ↦ α ω i j) μ) ∧
      (∀ i j, ∫ ω, α ω i j ∂μ = 0) ∧
      (∀ i₁ i₂ j, ∫ ω, α ω i₁ j * α ω i₂ j ∂μ = Sigma i₁ i₂) ∧
      (∀ i j, Integrable (fun ω ↦ (α ω i j) ^ 4) μ) ∧
      (∀ i j, ∫ ω, (α ω i j) ^ 4 ∂μ ≤ M₄) := Iff.rfl

theorem IsZeroMeanCovFourthMomentCols.submatrix_cols {d n n' : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {α : Ω → Matrix (Fin d) (Fin n) ℝ} {μ : Measure Ω} {Sigma : Matrix (Fin d) (Fin d) ℝ} {M₄ : ℝ}
    (hα : IsZeroMeanCovFourthMomentCols α μ Sigma M₄)
    {e : Fin n' → Fin n} (he : Function.Injective e) :
    IsZeroMeanCovFourthMomentCols (fun ω ↦ (α ω).submatrix id e) μ Sigma M₄ :=
  ⟨hα.1.precomp he, fun i j ↦ hα.2.1 i (e j), fun i j ↦ hα.2.2.1 i (e j),
    fun i₁ i₂ j ↦ hα.2.2.2.1 i₁ i₂ (e j), fun i j ↦ hα.2.2.2.2.1 i (e j),
    fun i j ↦ hα.2.2.2.2.2 i (e j)⟩

private lemma integrable_mul_of_integrable_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ}
    (hf1 : Integrable f μ) (hg1 : Integrable g μ)
    (hf4 : Integrable (fun ω ↦ (f ω) ^ 4) μ) (hg4 : Integrable (fun ω ↦ (g ω) ^ 4) μ) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  refine Integrable.mono' (((hf4.add hg4).add (integrable_const (2 : ℝ))).div_const 4)
    (hf1.aestronglyMeasurable.mul hg1.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  dsimp only [Pi.add_apply, Pi.div_apply]
  have h1 : 2 * (|f ω| * |g ω|) ≤ (f ω) ^ 2 + (g ω) ^ 2 := by
    nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
  have h2 : 2 * (f ω) ^ 2 ≤ (f ω) ^ 4 + 1 := by nlinarith [sq_nonneg ((f ω) ^ 2 - 1)]
  have h3 : 2 * (g ω) ^ 2 ≤ (g ω) ^ 4 + 1 := by nlinarith [sq_nonneg ((g ω) ^ 2 - 1)]
  linarith

private lemma integrable_sq_diff_cov {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ}
    (hf1 : Integrable f μ) (hg1 : Integrable g μ)
    (hf4 : Integrable (fun ω ↦ (f ω) ^ 4) μ) (hg4 : Integrable (fun ω ↦ (g ω) ^ 4) μ)
    (c : ℝ) :
    Integrable (fun ω ↦ (f ω * g ω - c) ^ 2) μ := by
  refine Integrable.mono'
    ((hf4.add hg4).add (integrable_const (2 * c ^ 2)))
    ((hf1.aestronglyMeasurable.mul hg1.aestronglyMeasurable).sub
      aestronglyMeasurable_const |>.pow 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.add_apply]
  have h1 : (f ω * g ω - c) ^ 2 ≤ 2 * ((f ω * g ω) ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (f ω * g ω + c)]
  have h2 : 2 * ((f ω) ^ 2 * (g ω) ^ 2) ≤ (f ω) ^ 4 + (g ω) ^ 4 := by
    nlinarith [sq_nonneg ((f ω) ^ 2 - (g ω) ^ 2)]
  nlinarith [show (f ω * g ω) ^ 2 = (f ω) ^ 2 * (g ω) ^ 2 by ring]

/-- Spectral norm bound `‖α‖ = O_P(√n)` for columnwise independent mean-zero matrices with finite
covariance `Sigma` and finite fourth moment. -/
theorem norm_cols_isBigOInProb {ι : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)] {l : Filter ι}
    {d : ℕ} {n : ι → ℕ} {α : ∀ k, Ω k → Matrix (Fin d) (Fin (n k)) ℝ}
    {Sigma : Matrix (Fin d) (Fin d) ℝ} {M₄ : ℝ}
    (hα : ∀ᶠ k in l, IsZeroMeanCovFourthMomentCols (α k) (μ k) Sigma M₄) :
    IsBigOInProb μ l (fun k ω ↦ ‖α k ω‖) (fun k ↦ Real.sqrt (n k : ℝ)) := by
  let g : ∀ k, Ω k → ℝ := fun k ω ↦ ∑ i : Fin d, ∑ j : Fin (n k), (α k ω i j) ^ 2
  refine isBigOInProb_of_sq_le_integrable (g := g) (C := max Sigma.trace 0)
    (Eventually.of_forall fun k ω ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _)
    (Eventually.of_forall fun k ω ↦ ?_) ?_ ?_
  · have hle := Matrix.l2_opNorm_le_frobenius (α k ω)
    have hnn : 0 ≤ g k ω :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (Real.sq_sqrt hnn)
  · filter_upwards [hα] with k hk
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    simpa [pow_two] using integrable_mul_of_integrable_pow_four (hk.2.1 i j) (hk.2.1 i j)
      (hk.2.2.2.2.1 i j) (hk.2.2.2.2.1 i j)
  · filter_upwards [hα] with k hk
    have hint_ij : ∀ i j, Integrable (fun ω ↦ (α k ω i j) ^ 2) (μ k) := fun i j ↦ by
      simpa [pow_two] using integrable_mul_of_integrable_pow_four (hk.2.1 i j) (hk.2.1 i j)
        (hk.2.2.2.2.1 i j) (hk.2.2.2.2.1 i j)
    have heq : ∫ ω, g k ω ∂(μ k) = (n k : ℝ) * Sigma.trace := by
      calc ∫ ω, g k ω ∂(μ k)
          = ∑ i : Fin d, ∫ ω, ∑ j : Fin (n k), (α k ω i j) ^ 2 ∂(μ k) := by
            simp only [g]
            exact integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j
        _ = ∑ i : Fin d, ∑ j : Fin (n k), ∫ ω, (α k ω i j) ^ 2 ∂(μ k) :=
            Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_ij i j
        _ = ∑ i : Fin d, ∑ _j : Fin (n k), Sigma i i :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              simpa [pow_two] using hk.2.2.2.1 i i j
        _ = (∑ i : Fin d, Sigma i i) * (n k : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← Finset.mul_sum, mul_comm]
        _ = (n k : ℝ) * Sigma.trace := by
            rw [mul_comm]; rfl
    rw [heq, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)

/-- Sample covariance LLN rate `‖n⁻¹ • (α * αᵀ) - Sigma‖ = O_P(n^{-1/2})` via columnwise
independence and finite fourth moments. -/
theorem sampleCov_sub_isBigOInProb {ι : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)] {l : Filter ι}
    {d : ℕ} {n : ι → ℕ} {α : ∀ k, Ω k → Matrix (Fin d) (Fin (n k)) ℝ}
    {Sigma : Matrix (Fin d) (Fin d) ℝ} {M₄ : ℝ}
    (hn : ∀ᶠ k in l, 0 < n k)
    (hα : ∀ᶠ k in l, IsZeroMeanCovFourthMomentCols (α k) (μ k) Sigma M₄) :
    IsBigOInProb μ l (fun k ω ↦ ‖(n k : ℝ)⁻¹ • (α k ω * (α k ω)ᵀ) - Sigma‖)
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := by
  let D : ∀ k, Ω k → Matrix (Fin d) (Fin d) ℝ :=
    fun k ω ↦ (n k : ℝ)⁻¹ • (α k ω * (α k ω)ᵀ) - Sigma
  let g : ∀ k, Ω k → ℝ := fun k ω ↦ ∑ i₁ : Fin d, ∑ i₂ : Fin d, (D k ω i₁ i₂) ^ 2
  let C : ℝ := (d : ℝ) ^ 2 * (max M₄ 0 + ∑ i₁ : Fin d, ∑ i₂ : Fin d, (Sigma i₁ i₂) ^ 2)
  refine isBigOInProb_of_sq_le_integrable (g := g) (C := C)
    (Eventually.of_forall fun k ω ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _)
    (Eventually.of_forall fun k ω ↦ ?_) ?_ ?_
  · have hle := Matrix.l2_opNorm_le_frobenius (D k ω)
    have hnn : 0 ≤ g k ω :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (Real.sq_sqrt hnn)
  · filter_upwards [hn, hα] with k hnk hk
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
    refine integrable_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦ ?_
    have hexpand : ∀ ω, (D k ω i₁ i₂) ^ 2 =
        ((n k : ℝ)⁻¹) ^ 2 * ∑ j₁ : Fin (n k), ∑ j₂ : Fin (n k),
          (α k ω i₁ j₁ * α k ω i₂ j₁ - Sigma i₁ i₂) *
            (α k ω i₁ j₂ * α k ω i₂ j₂ - Sigma i₁ i₂) := by
      intro ω
      have hcoord : D k ω i₁ i₂ = (n k : ℝ)⁻¹ * ∑ j : Fin (n k),
          (α k ω i₁ j * α k ω i₂ j - Sigma i₁ i₂) := by
        simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Matrix.transpose_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_sub]
        field_simp [hn_pos.ne']
      rw [hcoord, mul_pow,
        show (∑ j : Fin (n k), (α k ω i₁ j * α k ω i₂ j - Sigma i₁ i₂)) ^ 2 =
          ∑ j₁ : Fin (n k), ∑ j₂ : Fin (n k),
            (α k ω i₁ j₁ * α k ω i₂ j₁ - Sigma i₁ i₂) *
              (α k ω i₁ j₂ * α k ω i₂ j₂ - Sigma i₁ i₂) by rw [sq, Finset.sum_mul_sum]]
    simp_rw [hexpand]
    refine (integrable_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ ?_).const_mul _
    let Z : Fin (n k) → Ω k → ℝ := fun j ω ↦ α k ω i₁ j * α k ω i₂ j - Sigma i₁ i₂
    have hZ2 : ∀ j, Integrable (fun ω ↦ (Z j ω) ^ 2) (μ k) := fun j ↦
      integrable_sq_diff_cov (hk.2.1 i₁ j) (hk.2.1 i₂ j)
        (hk.2.2.2.2.1 i₁ j) (hk.2.2.2.2.1 i₂ j) (Sigma i₁ i₂)
    refine Integrable.mono' (((hZ2 j₁).add (hZ2 j₂)).div_const 2)
      (((hk.2.1 i₁ j₁).aestronglyMeasurable.mul (hk.2.1 i₂ j₁).aestronglyMeasurable |>.sub
        aestronglyMeasurable_const).mul
       ((hk.2.1 i₁ j₂).aestronglyMeasurable.mul (hk.2.1 i₂ j₂).aestronglyMeasurable |>.sub
        aestronglyMeasurable_const)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    dsimp only [Pi.add_apply, Pi.div_apply]
    nlinarith [sq_nonneg (|Z j₁ ω| - |Z j₂ ω|), sq_abs (Z j₁ ω), sq_abs (Z j₂ ω)]
  · filter_upwards [hn, hα] with k hnk hk
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
    have hentry_int : ∀ i₁ i₂ j₁ j₂, Integrable (fun ω ↦
        (α k ω i₁ j₁ * α k ω i₂ j₁ - Sigma i₁ i₂) *
          (α k ω i₁ j₂ * α k ω i₂ j₂ - Sigma i₁ i₂)) (μ k) := fun i₁ i₂ j₁ j₂ ↦ by
      let Z : Fin (n k) → Ω k → ℝ := fun j ω ↦ α k ω i₁ j * α k ω i₂ j - Sigma i₁ i₂
      have hZ2 : ∀ j, Integrable (fun ω ↦ (Z j ω) ^ 2) (μ k) := fun j ↦
        integrable_sq_diff_cov (hk.2.1 i₁ j) (hk.2.1 i₂ j)
          (hk.2.2.2.2.1 i₁ j) (hk.2.2.2.2.1 i₂ j) (Sigma i₁ i₂)
      refine Integrable.mono' (((hZ2 j₁).add (hZ2 j₂)).div_const 2)
        (((hk.2.1 i₁ j₁).aestronglyMeasurable.mul (hk.2.1 i₂ j₁).aestronglyMeasurable |>.sub
          aestronglyMeasurable_const).mul
         ((hk.2.1 i₁ j₂).aestronglyMeasurable.mul (hk.2.1 i₂ j₂).aestronglyMeasurable |>.sub
          aestronglyMeasurable_const)) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      dsimp only [Pi.add_apply, Pi.div_apply]
      nlinarith [sq_nonneg (|Z j₁ ω| - |Z j₂ ω|), sq_abs (Z j₁ ω), sq_abs (Z j₂ ω)]
    have hD_int : ∀ i₁ i₂, Integrable (fun ω ↦ (D k ω i₁ i₂) ^ 2) (μ k) := fun i₁ i₂ ↦ by
      have hexpand : ∀ ω, (D k ω i₁ i₂) ^ 2 = ((n k : ℝ)⁻¹) ^ 2 * ∑ j₁ : Fin (n k),
          ∑ j₂ : Fin (n k),
            (α k ω i₁ j₁ * α k ω i₂ j₁ - Sigma i₁ i₂) *
              (α k ω i₁ j₂ * α k ω i₂ j₂ - Sigma i₁ i₂) := by
        intro ω
        have hcoord : D k ω i₁ i₂ = (n k : ℝ)⁻¹ * ∑ j : Fin (n k),
            (α k ω i₁ j * α k ω i₂ j - Sigma i₁ i₂) := by
          simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
            Matrix.transpose_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_sub]
          field_simp [hn_pos.ne']
        rw [hcoord, mul_pow,
          show (∑ j : Fin (n k), (α k ω i₁ j * α k ω i₂ j - Sigma i₁ i₂)) ^ 2 =
            ∑ j₁ : Fin (n k), ∑ j₂ : Fin (n k),
              (α k ω i₁ j₁ * α k ω i₂ j₁ - Sigma i₁ i₂) *
                (α k ω i₁ j₂ * α k ω i₂ j₂ - Sigma i₁ i₂) by rw [sq, Finset.sum_mul_sum]]
      simp_rw [hexpand]
      exact (integrable_finsetSum _ fun j₁ _ ↦
        integrable_finsetSum _ fun j₂ _ ↦ hentry_int i₁ i₂ j₁ j₂).const_mul _
    have hper : ∀ i₁ i₂, ∫ ω, (D k ω i₁ i₂) ^ 2 ∂(μ k) ≤
        (n k : ℝ)⁻¹ * (max M₄ 0 + (Sigma i₁ i₂) ^ 2) := fun i₁ i₂ ↦ by
      let Z : Fin (n k) → Ω k → ℝ := fun j ω ↦ α k ω i₁ j * α k ω i₂ j - Sigma i₁ i₂
      have hZ_mean : ∀ j, ∫ ω, Z j ω ∂(μ k) = 0 := fun j ↦ by
        have hm := integrable_mul_of_integrable_pow_four (hk.2.1 i₁ j) (hk.2.1 i₂ j)
          (hk.2.2.2.2.1 i₁ j) (hk.2.2.2.2.1 i₂ j)
        rw [integral_sub hm (integrable_const _), integral_const, probReal_univ, one_smul,
          hk.2.2.2.1 i₁ i₂ j, sub_self]
      have hZ_cross : ∀ j₁ j₂, j₁ ≠ j₂ → ∫ ω, Z j₁ ω * Z j₂ ω ∂(μ k) = 0 := fun j₁ j₂ hne ↦ by
        let φ : (Fin d → ℝ) → ℝ := fun col ↦ col i₁ * col i₂ - Sigma i₁ i₂
        have hφ : Measurable φ :=
          ((measurable_pi_apply i₁).mul (measurable_pi_apply i₂)).sub measurable_const
        have hind : IndepFun (Z j₁) (Z j₂) (μ k) := (hk.1.indepFun hne).comp hφ hφ
        have ha1 : AEStronglyMeasurable (Z j₁) (μ k) :=
          ((hk.2.1 i₁ j₁).aestronglyMeasurable.mul
            (hk.2.1 i₂ j₁).aestronglyMeasurable).sub aestronglyMeasurable_const
        have ha2 : AEStronglyMeasurable (Z j₂) (μ k) :=
          ((hk.2.1 i₁ j₂).aestronglyMeasurable.mul
            (hk.2.1 i₂ j₂).aestronglyMeasurable).sub aestronglyMeasurable_const
        rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind ha1 ha2,
          hZ_mean j₁, zero_mul]
      have hZ_diag : ∀ j, ∫ ω, Z j ω * Z j ω ∂(μ k) ≤ max M₄ 0 + (Sigma i₁ i₂) ^ 2 := fun j ↦ by
        have hprod_int := integrable_mul_of_integrable_pow_four (hk.2.1 i₁ j) (hk.2.1 i₂ j)
          (hk.2.2.2.2.1 i₁ j) (hk.2.2.2.2.1 i₂ j)
        have hsq_int : Integrable (fun ω ↦ (α k ω i₁ j * α k ω i₂ j) ^ 2) (μ k) := by
          refine Integrable.mono' (((hk.2.2.2.2.1 i₁ j).add (hk.2.2.2.2.1 i₂ j)).div_const 2)
            ((hk.2.1 i₁ j).aestronglyMeasurable.mul
              (hk.2.1 i₂ j).aestronglyMeasurable |>.pow 2) (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          dsimp only [Pi.add_apply, Pi.div_apply]
          have h2 : 2 * (α k ω i₁ j * α k ω i₂ j) ^ 2 ≤ (α k ω i₁ j) ^ 4 + (α k ω i₂ j) ^ 4 := by
            nlinarith [sq_nonneg ((α k ω i₁ j) ^ 2 - (α k ω i₂ j) ^ 2)]
          linarith
        have hid : ∫ ω, Z j ω * Z j ω ∂(μ k) =
            (∫ ω, (α k ω i₁ j * α k ω i₂ j) ^ 2 ∂(μ k)) - (Sigma i₁ i₂) ^ 2 := by
          have h12 : Integrable (fun ω ↦ (α k ω i₁ j * α k ω i₂ j) ^ 2 -
              (2 * Sigma i₁ i₂) * (α k ω i₁ j * α k ω i₂ j)) (μ k) :=
            hsq_int.sub (hprod_int.const_mul (2 * Sigma i₁ i₂))
          have hfun : ∫ ω, Z j ω * Z j ω ∂(μ k) =
              ∫ ω, ((α k ω i₁ j * α k ω i₂ j) ^ 2 -
                (2 * Sigma i₁ i₂) * (α k ω i₁ j * α k ω i₂ j)) +
                (Sigma i₁ i₂) ^ 2 ∂(μ k) := by
            congr 1; ext ω; simp only [Z]; ring
          rw [hfun, integral_add h12 (integrable_const ((Sigma i₁ i₂) ^ 2)),
            integral_sub hsq_int (hprod_int.const_mul _), integral_const_mul, integral_const,
            probReal_univ, one_smul, hk.2.2.2.1 i₁ i₂ j]
          ring
        have hsq_le : ∫ ω, (α k ω i₁ j * α k ω i₂ j) ^ 2 ∂(μ k) ≤ max M₄ 0 := by
          have hbound : ∫ ω, (α k ω i₁ j * α k ω i₂ j) ^ 2 ∂(μ k) ≤
              ∫ ω, ((α k ω i₁ j) ^ 4 + (α k ω i₂ j) ^ 4) / 2 ∂(μ k) := by
            refine integral_mono hsq_int
              (((hk.2.2.2.2.1 i₁ j).add (hk.2.2.2.2.1 i₂ j)).div_const 2) fun ω ↦ ?_
            nlinarith [sq_nonneg ((α k ω i₁ j) ^ 2 - (α k ω i₂ j) ^ 2)]
          rw [integral_div, integral_add (hk.2.2.2.2.1 i₁ j) (hk.2.2.2.2.1 i₂ j)] at hbound
          have h41 := (hk.2.2.2.2.2 i₁ j).trans (le_max_left M₄ 0)
          have h42 := (hk.2.2.2.2.2 i₂ j).trans (le_max_left M₄ 0)
          linarith
        have hsig_nn : 0 ≤ (Sigma i₁ i₂) ^ 2 := sq_nonneg _
        linarith
      have hexpand : ∀ ω, (D k ω i₁ i₂) ^ 2 =
          ((n k : ℝ)⁻¹) ^ 2 * ∑ j₁ : Fin (n k), ∑ j₂ : Fin (n k), Z j₁ ω * Z j₂ ω := by
        intro ω
        have hcoord : D k ω i₁ i₂ = (n k : ℝ)⁻¹ * ∑ j : Fin (n k), Z j ω := by
          simp only [D, Z, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
            Matrix.transpose_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_sub]
          field_simp [hn_pos.ne']
        rw [hcoord, mul_pow,
          show (∑ j : Fin (n k), Z j ω) ^ 2 = ∑ j₁ : Fin (n k), ∑ j₂ : Fin (n k), Z j₁ ω * Z j₂ ω
            by rw [sq, Finset.sum_mul_sum]]
      simp_rw [hexpand]
      rw [integral_const_mul, integral_finsetSum _ fun j₁ _ ↦
        integrable_finsetSum _ fun j₂ _ ↦ hentry_int i₁ i₂ j₁ j₂]
      simp_rw [integral_finsetSum _ fun j₂ _ ↦ hentry_int i₁ i₂ _ j₂]
      have hdiag_sum : ∑ j₁ : Fin (n k), ∑ j₂ : Fin (n k), ∫ ω, Z j₁ ω * Z j₂ ω ∂(μ k) =
          ∑ j : Fin (n k), ∫ ω, Z j ω * Z j ω ∂(μ k) := by
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ hZ_cross j₁ j₂ hne.symm)
          (fun h ↦ absurd (Finset.mem_univ j₁) h)]
      rw [hdiag_sum]
      calc ((n k : ℝ)⁻¹) ^ 2 * ∑ j : Fin (n k), ∫ ω, Z j ω * Z j ω ∂(μ k)
          ≤ ((n k : ℝ)⁻¹) ^ 2 * ∑ _j : Fin (n k), (max M₄ 0 + (Sigma i₁ i₂) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hZ_diag j) (by positivity)
        _ = (n k : ℝ)⁻¹ * (max M₄ 0 + (Sigma i₁ i₂) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
    rw [show ∫ ω, g k ω ∂(μ k) = ∑ i₁ : Fin d, ∑ i₂ : Fin d, ∫ ω, (D k ω i₁ i₂) ^ 2 ∂(μ k) by
      simp only [g]
      rw [integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦ hD_int i₁ i₂]
      exact Finset.sum_congr rfl fun i₁ _ ↦
        integral_finsetSum _ fun i₂ _ ↦ hD_int i₁ i₂]
    calc ∑ i₁ : Fin d, ∑ i₂ : Fin d, ∫ ω, (D k ω i₁ i₂) ^ 2 ∂(μ k)
        ≤ ∑ i₁ : Fin d, ∑ i₂ : Fin d, (n k : ℝ)⁻¹ * (max M₄ 0 + (Sigma i₁ i₂) ^ 2) :=
          Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦ hper i₁ i₂
      _ ≤ ∑ _i₁ : Fin d, ∑ _i₂ : Fin d, (n k : ℝ)⁻¹ *
            (max M₄ 0 + ∑ a : Fin d, ∑ b : Fin d, (Sigma a b) ^ 2) := by
          refine Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦ ?_
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
          exact Finset.single_le_sum (f := fun a : Fin d ↦ ∑ b : Fin d, (Sigma a b) ^ 2)
            (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₁)
            |>.trans' (Finset.single_le_sum (f := fun b : Fin d ↦ (Sigma i₁ b) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₂))
      _ = C * ((Real.sqrt (n k : ℝ))⁻¹) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C]
          rw [inv_pow, Real.sq_sqrt hn_pos.le]
          ring

end ColumnFactorBounds

end Papers.arxiv_2310_01918
