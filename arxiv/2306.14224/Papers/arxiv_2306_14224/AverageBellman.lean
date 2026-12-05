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

public import Papers.arxiv_2306_14224.SpanBanach
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Time-Dependent Discounted Bellman Equation (`Theorem 1`)

Formalization of the dynamic programming contraction operator $\Phi$ on $C_{sp}$ (`TimeSpanBCF E`),
trajectory telescoping bounds, and Theorem `\ref{thm1}` of Łukasz Stettner, *Long run stochastic
control problems with general discounting* (`arXiv:2306.14224`, Section 2).

## Main declarations

- `Papers.«arxiv-2306.14224».bellmanDiscountOp`: dynamic programming Bellman contraction operator
  $\Phi$ on the quotient Banach space $C_{sp}$ (`TimeSpanBCF E`).
- `Papers.«arxiv-2306.14224».thm1`: existence of solutions $(w, (\lambda(i)))$ to the
  time-dependent discounted Bellman equation `\eqref{B1}`, characterization `\eqref{vv1}` of
  $v^g(k, x)$, and optimality of the measurable selector strategy $\hat{V}$.

## Source correspondence

Corresponds to `Ge.tex` (`arXiv:2306.14224`, Section 2 lines
113–174, Equations `\eqref{B1}`, `\eqref{vv1}`, `\eqref{tr}`–`\eqref{r6}`).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2306_14224

section AnalyticHelpers

/-- Comparison of `liminf` for bounded sequences up to an asymptotically vanishing perturbation. -/
lemma liminf_le_liminf_of_eventually_le_add {f g r : ℕ → ℝ} {B : ℝ}
    (hf : ∀ n, |f n| ≤ B) (hg : ∀ n, |g n| ≤ B)
    (hr : Tendsto r atTop (𝓝 0)) (hle : ∀ᶠ n in atTop, f n ≤ g n + r n) :
    liminf f atTop ≤ liminf g atTop := by
  have hbdd_g : BddAbove {a : ℝ | ∀ᶠ n in atTop, a ≤ g n} :=
    ⟨B, fun a ha ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp ha
      exact (hN N le_rfl).trans (abs_le.mp (hg N)).2⟩
  have hne_f : {a : ℝ | ∀ᶠ n in atTop, a ≤ f n}.Nonempty :=
    ⟨-B, eventually_atTop.mpr ⟨0, fun n _ ↦ (abs_le.mp (hf n)).1⟩⟩
  refine csSup_le hne_f fun a ha ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hr_ev : ∀ᶠ n in atTop, r n < ε := by
    filter_upwards [(Metric.tendsto_nhds.mp hr) ε hε] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact (abs_lt.mp hn).2
  have ha_g : a - ε ∈ {b : ℝ | ∀ᶠ n in atTop, b ≤ g n} := by
    filter_upwards [ha, hle, hr_ev] with n hfa hfg hrn
    change a ≤ f n at hfa
    linarith
  have hle_sup := le_csSup hbdd_g ha_g
  change a - ε ≤ liminf g atTop at hle_sup
  linarith

lemma liminf_eq_liminf_of_eventually_abs_sub_le {f g r : ℕ → ℝ} {B : ℝ}
    (hf : ∀ n, |f n| ≤ B) (hg : ∀ n, |g n| ≤ B)
    (hr : Tendsto r atTop (𝓝 0)) (hdiff : ∀ᶠ n in atTop, |f n - g n| ≤ r n) :
    liminf f atTop = liminf g atTop := by
  refine le_antisymm ?_ ?_
  · refine liminf_le_liminf_of_eventually_le_add hf hg hr ?_
    filter_upwards [hdiff] with n hn
    linarith [(abs_le.mp hn).2]
  · refine liminf_le_liminf_of_eventually_le_add hg hf hr ?_
    filter_upwards [hdiff] with n hn
    linarith [(abs_le.mp hn).1]

lemma tendsto_const_mul_inv_of_tendsto_atTop {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (C : ℝ) :
    Tendsto (fun n ↦ C * (s n)⁻¹) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n ↦ (s n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hs
  simpa using tendsto_const_nhds.mul hinv

lemma iSup_sub_const {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (hf : BddAbove (Set.range f)) (c : ℝ) :
    (⨆ i, (f i - c)) = (⨆ i, f i) - c := by
  have hbdd' : BddAbove (Set.range fun i ↦ f i - c) := by
    obtain ⟨M, hM⟩ := hf
    exact ⟨M - c, by rintro _ ⟨i, rfl⟩; linarith [hM ⟨i, rfl⟩]⟩
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun i ↦ sub_le_sub_right (le_ciSup hf i) c
  · have h1 : (⨆ i, f i) ≤ (⨆ i, (f i - c)) + c :=
      ciSup_le fun i ↦ by linarith [le_ciSup hbdd' i]
    linarith

lemma integral_finset_sum_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hsum_int : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert b t hb iht =>
      intro hft
      simp only [Finset.sum_insert hb]
      exact (hft b (Finset.mem_insert_self b t)).add
        (iht fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (hsum_int s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

lemma integral_trajMeasure_state_zero {E U : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [MeasurableSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P] (x₀ : E) (V : AdmissibleStrategy E U)
    {f : E → ℝ} (hf : Measurable f) :
    ∫ ω, f (ω 0).1 ∂trajMeasure P x₀ V = f x₀ := by
  have heq : (fun ω : ℕ → E × U ↦ f (ω 0).1) =
      fun ω ↦ f ((Prod.fst ∘ fun ω' : ℕ → E × U ↦ ω' 0) ω) := rfl
  have hmap0 : (trajMeasure P x₀ V).map (Prod.fst ∘ fun ω' : ℕ → E × U ↦ ω' 0) =
      Measure.dirac x₀ := trajMeasure_map_state_zero P x₀ V
  rw [heq, ← integral_map (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
    hf.aestronglyMeasurable, hmap0, integral_dirac]

end AnalyticHelpers

section StageContinuity

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [Nonempty E]
  [TopologicalSpace U] [MeasurableSpace U]

/-- One-step dynamic programming stage payoff
$H_i(x, a) = \phi(i) c(x, a) + \int_E w(i+1, y)\,\mathbb{P}^a(x, dy)$. -/
def bellmanDiscountStage (P : Kernel (E × U) E) (φ : ℕ → ℝ) (c : (E × U) →ᵇ ℝ)
    (w : TimeSpanBCF E) (i : ℕ) (q : E × U) : ℝ :=
  φ i * c q + ∫ y, w.toSeq (i + 1) y ∂P q

lemma bellmanDiscountStage_def (P : Kernel (E × U) E) (φ : ℕ → ℝ) (c : (E × U) →ᵇ ℝ)
    (w : TimeSpanBCF E) (i : ℕ) (q : E × U) :
    bellmanDiscountStage P φ c w i q =
      φ i * c q + ∫ y, w.toSeq (i + 1) y ∂P q := rfl

lemma continuous_bellmanDiscountStage {P : Kernel (E × U) E} (hA2 : SatisfiesA2 P)
    (φ : ℕ → ℝ) (c : (E × U) →ᵇ ℝ) (w : TimeSpanBCF E) (i : ℕ) :
    Continuous (bellmanDiscountStage P φ c w i) :=
  (continuous_const.mul c.continuous).add (hA2 (w.toSeq (i + 1)))

end StageContinuity

section BellmanOperators

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [Nonempty E] [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]

lemma abs_iSup_bellmanDiscountStage_le {P : Kernel (E × U) E} [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (hA2 : SatisfiesA2 P)
    (w : TimeSpanBCF E) (i : ℕ) (z : E) :
    |⨆ a : U, bellmanDiscountStage P φ c w i (z, a)| ≤ ‖c‖ + w.spanSupNorm := by
  have hcont_z : Continuous (fun a : U ↦ bellmanDiscountStage P φ c w i (z, a)) :=
    (continuous_bellmanDiscountStage hA2 φ c w i).comp (continuous_const.prodMk continuous_id)
  obtain ⟨a₀, _, ha₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_z.continuousOn
  have hbdd_z : BddAbove (Set.range fun a : U ↦ bellmanDiscountStage P φ c w i (z, a)) := by
    simpa using isCompact_univ.bddAbove_image hcont_z.continuousOn
  have heq : (⨆ a : U, bellmanDiscountStage P φ c w i (z, a)) =
      bellmanDiscountStage P φ c w i (z, a₀) :=
    le_antisymm (ciSup_le fun a ↦ ha₀ (mem_univ a)) (le_ciSup hbdd_z a₀)
  rw [heq]
  unfold bellmanDiscountStage
  have h1 : |φ i * c (z, a₀)| ≤ ‖c‖ := by
    rw [abs_mul, abs_of_nonneg (hφ.nonneg i)]
    calc
      φ i * |c (z, a₀)| ≤ 1 * ‖c‖ :=
        mul_le_mul (hφ.le_one i) (c.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
      _ = ‖c‖ := one_mul _
  have h2 : |∫ y, w.toSeq (i + 1) y ∂P (z, a₀)| ≤ w.spanSupNorm :=
    (abs_integral_le_integral_abs).trans
      ((integral_mono
        ((BoundedMeasurable.ofBCF (w.toSeq (i + 1))).integrable (P (z, a₀))).abs
        (integrable_const ‖w.toSeq (i + 1)‖)
        (fun y ↦ (w.toSeq (i + 1)).norm_coe_le_norm y)).trans
        (by simpa using w.norm_toSeq_le_spanSupNorm (i + 1)))
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Unnormalized Bellman operator
$$\Phi_{\mathrm{raw}} w(i, x) =
  \sup_{a \in U} [\phi(i) c(x, a) + \int w(i+1, y)\,\mathbb{P}^a(x, dy)]$$
as a bounded continuous function on $E$ at each time slice $i \in \mathbb{N}$. -/
def bellmanDiscountSlice (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (hA2 : SatisfiesA2 P)
    (w : TimeSpanBCF E) (i : ℕ) : E →ᵇ ℝ where
  toFun x := ⨆ a : U, bellmanDiscountStage P φ c w i (x, a)
  continuous_toFun := continuous_iSup_compact (continuous_bellmanDiscountStage hA2 φ c w i)
  map_bounded' := by
    refine ⟨2 * (‖c‖ + w.spanSupNorm), fun x x' ↦ ?_⟩
    have hbx := abs_iSup_bellmanDiscountStage_le hφ c hA2 w i x
    have hbx' := abs_iSup_bellmanDiscountStage_le hφ c hA2 w i x'
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(abs_le.mp hbx).1, (abs_le.mp hbx).2,
      (abs_le.mp hbx').1, (abs_le.mp hbx').2]

@[simp]
lemma bellmanDiscountSlice_apply (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (hA2 : SatisfiesA2 P)
    (w : TimeSpanBCF E) (i : ℕ) (x : E) :
    bellmanDiscountSlice P hφ c hA2 w i x =
      ⨆ a : U, bellmanDiscountStage P φ c w i (x, a) := rfl

/-- Key pairwise oscillation inequality `\eqref{r3}` for `bellmanDiscountSlice`. -/
lemma bellmanDiscountSlice_diff_sub_le {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (hA2 : SatisfiesA2 P)
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (w₁ w₂ : TimeSpanBCF E) (i : ℕ) (x x' : E) :
    (bellmanDiscountSlice P hφ c hA2 w₁ i x - bellmanDiscountSlice P hφ c hA2 w₂ i x) -
      (bellmanDiscountSlice P hφ c hA2 w₁ i x' - bellmanDiscountSlice P hφ c hA2 w₂ i x') ≤
      Δ * rawSpan ((w₁ - w₂).toSeq (i + 1)) := by
  have hcont₁ : Continuous (fun a : U ↦ bellmanDiscountStage P φ c w₁ i (x, a)) :=
    (continuous_bellmanDiscountStage hA2 φ c w₁ i).comp (continuous_const.prodMk continuous_id)
  have hcont₂ : Continuous (fun a : U ↦ bellmanDiscountStage P φ c w₂ i (x', a)) :=
    (continuous_bellmanDiscountStage hA2 φ c w₂ i).comp (continuous_const.prodMk continuous_id)
  obtain ⟨a₁, _, ha₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont₁.continuousOn
  obtain ⟨a₂, _, ha₂⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont₂.continuousOn
  have hbdd₁_x : BddAbove (Set.range fun a : U ↦ bellmanDiscountStage P φ c w₁ i (x, a)) := by
    simpa using isCompact_univ.bddAbove_image hcont₁.continuousOn
  have hbdd₂_x : BddAbove (Set.range fun a : U ↦ bellmanDiscountStage P φ c w₂ i (x, a)) := by
    simpa using isCompact_univ.bddAbove_image
      ((continuous_bellmanDiscountStage hA2 φ c w₂ i).comp
        (continuous_const.prodMk continuous_id)).continuousOn
  have hbdd₁_x' : BddAbove (Set.range fun a : U ↦ bellmanDiscountStage P φ c w₁ i (x', a)) := by
    simpa using isCompact_univ.bddAbove_image
      ((continuous_bellmanDiscountStage hA2 φ c w₁ i).comp
        (continuous_const.prodMk continuous_id)).continuousOn
  have hbdd₂_x' : BddAbove (Set.range fun a : U ↦ bellmanDiscountStage P φ c w₂ i (x', a)) := by
    simpa using isCompact_univ.bddAbove_image hcont₂.continuousOn
  have heq₁ : bellmanDiscountSlice P hφ c hA2 w₁ i x =
      bellmanDiscountStage P φ c w₁ i (x, a₁) :=
    le_antisymm (ciSup_le fun a ↦ ha₁ (mem_univ a)) (le_ciSup hbdd₁_x a₁)
  have heq₂ : bellmanDiscountSlice P hφ c hA2 w₂ i x' =
      bellmanDiscountStage P φ c w₂ i (x', a₂) :=
    le_antisymm (ciSup_le fun a ↦ ha₂ (mem_univ a)) (le_ciSup hbdd₂_x' a₂)
  have hle₂ : bellmanDiscountStage P φ c w₂ i (x, a₁) ≤
      bellmanDiscountSlice P hφ c hA2 w₂ i x := le_ciSup hbdd₂_x a₁
  have hle₁ : bellmanDiscountStage P φ c w₁ i (x', a₂) ≤
      bellmanDiscountSlice P hφ c hA2 w₁ i x' := le_ciSup hbdd₁_x' a₂
  have hdiff_int :
      (bellmanDiscountStage P φ c w₁ i (x, a₁) - bellmanDiscountStage P φ c w₂ i (x, a₁)) -
        (bellmanDiscountStage P φ c w₁ i (x', a₂) - bellmanDiscountStage P φ c w₂ i (x', a₂)) =
      (∫ y, ((w₁ - w₂).toSeq (i + 1)) y ∂P (x, a₁)) -
        (∫ y, ((w₁ - w₂).toSeq (i + 1)) y ∂P (x', a₂)) := by
    unfold bellmanDiscountStage
    have hint1 : ∫ y, ((w₁ - w₂).toSeq (i + 1)) y ∂P (x, a₁) =
        (∫ y, w₁.toSeq (i + 1) y ∂P (x, a₁)) - (∫ y, w₂.toSeq (i + 1) y ∂P (x, a₁)) :=
      integral_sub ((BoundedMeasurable.ofBCF (w₁.toSeq (i + 1))).integrable (P (x, a₁)))
        ((BoundedMeasurable.ofBCF (w₂.toSeq (i + 1))).integrable (P (x, a₁)))
    have hint2 : ∫ y, ((w₁ - w₂).toSeq (i + 1)) y ∂P (x', a₂) =
        (∫ y, w₁.toSeq (i + 1) y ∂P (x', a₂)) - (∫ y, w₂.toSeq (i + 1) y ∂P (x', a₂)) :=
      integral_sub ((BoundedMeasurable.ofBCF (w₁.toSeq (i + 1))).integrable (P (x', a₂)))
        ((BoundedMeasurable.ofBCF (w₂.toSeq (i + 1))).integrable (P (x', a₂)))
    linarith
  have hosc := integral_sub_integral_le_dobrushin_mul_rawSpan
    (fun {B} hB ↦ hA1.measure_sub_le x x' a₁ a₂ hB)
    ((w₁ - w₂).toSeq (i + 1)).continuous.measurable
    ((w₁ - w₂).toSeq (i + 1)).isBounded_range.bddAbove
    ((w₁ - w₂).toSeq (i + 1)).isBounded_range.bddBelow
  linarith

/-- Bellman operator $\Phi : C_{sp} \to C_{sp}$ defined by `\eqref{tr}` on `TimeSpanBCF E`. -/
def bellmanDiscountOp (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (hA2 : SatisfiesA2 P)
    (w : TimeSpanBCF E) : TimeSpanBCF E :=
  TimeSpanBCF.ofSeq (bellmanDiscountSlice P hφ c hA2 w) ⟨2 * (‖c‖ + w.spanSupNorm), by
    rintro _ ⟨i, rfl⟩
    exact rawSpan_le_two_mul_of_abs_le fun x ↦
      abs_iSup_bellmanDiscountStage_le hφ c hA2 w i x⟩

@[simp]
lemma bellmanDiscountOp_toSeq (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (hA2 : SatisfiesA2 P)
    (w : TimeSpanBCF E) (i : ℕ) :
    (bellmanDiscountOp P hφ c hA2 w).toSeq i =
      bellmanDiscountSlice P hφ c hA2 w i -
        BoundedContinuousFunction.const E
          (bellmanDiscountSlice P hφ c hA2 w i (Classical.arbitrary E)) := rfl

/-- Contraction property `\eqref{r4}`:
$\||\Phi w_1 - \Phi w_2\|| \le \Delta \||w_1 - w_2\||$. -/
theorem contractingWith_bellmanDiscountOp {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (hA2 : SatisfiesA2 P)
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) :
    ContractingWith ⟨Δ, hA1.nonneg⟩ (bellmanDiscountOp P hφ c hA2) := by
  refine ⟨NNReal.coe_lt_coe.mp hA1.lt_one, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine TimeSpanBCF.spanSupNorm_le_of_forall_rawSpan_le _ fun i ↦ ?_
  refine rawSpan_le_of_forall_sub_le fun x x' ↦ ?_
  have hpt : ((bellmanDiscountOp P hφ c hA2 w₁ - bellmanDiscountOp P hφ c hA2 w₂).toSeq i) x -
      ((bellmanDiscountOp P hφ c hA2 w₁ - bellmanDiscountOp P hφ c hA2 w₂).toSeq i) x' =
      (bellmanDiscountSlice P hφ c hA2 w₁ i x - bellmanDiscountSlice P hφ c hA2 w₂ i x) -
        (bellmanDiscountSlice P hφ c hA2 w₁ i x' - bellmanDiscountSlice P hφ c hA2 w₂ i x') := by
    change ((bellmanDiscountSlice P hφ c hA2 w₁ i x -
      bellmanDiscountSlice P hφ c hA2 w₁ i (Classical.arbitrary E)) +
      -(bellmanDiscountSlice P hφ c hA2 w₂ i x -
      bellmanDiscountSlice P hφ c hA2 w₂ i (Classical.arbitrary E))) -
      ((bellmanDiscountSlice P hφ c hA2 w₁ i x' -
      bellmanDiscountSlice P hφ c hA2 w₁ i (Classical.arbitrary E)) +
      -(bellmanDiscountSlice P hφ c hA2 w₂ i x' -
      bellmanDiscountSlice P hφ c hA2 w₂ i (Classical.arbitrary E))) = _
    ring
  rw [hpt]
  exact (bellmanDiscountSlice_diff_sub_le hA1 hA2 hφ c w₁ w₂ i x x').trans
    (mul_le_mul_of_nonneg_left ((w₁ - w₂).rawSpan_le_spanSupNorm (i + 1)) hA1.nonneg)

end BellmanOperators

/-! ### 2. Telescoping Policy Evaluation Lemmas -/

section Telescoping

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MeasurableSingletonClass E] [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- Trajectory reward upper bound `\eqref{r6}` along any admissible strategy `V`. -/
lemma integral_sum_weighted_reward_le {P : Kernel (E × U) E} [IsMarkovKernel P]
    (c : (E × U) →ᵇ ℝ) (α lam : ℕ → ℝ) (w : ℕ → E → ℝ)
    (hmw : ∀ j, Measurable (w j)) {Cw : ℝ} (hbw : ∀ j x, |w j x| ≤ Cw)
    (n : ℕ) (hbell : ∀ j < n, ∀ (x : E) (a : U),
      α j * (c (x, a) - lam j) + ∫ y, w (j + 1) y ∂P (x, a) ≤ w j x)
    (x₀ : E) (V : AdmissibleStrategy E U) :
    ∫ ω, ∑ j ∈ Finset.range n, α j * c (ω j) ∂trajMeasure P x₀ V ≤
      (∑ j ∈ Finset.range n, α j * lam j) + w 0 x₀ -
        ∫ ω, w n (ω n).1 ∂trajMeasure P x₀ V := by
  let μ := trajMeasure P x₀ V
  have hint_c : ∀ j : ℕ, Integrable (fun ω : ℕ → E × U ↦ α j * c (ω j)) μ := fun j ↦
    Integrable.of_bound ((c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
      |>.aestronglyMeasurable) (|α j| * ‖c‖) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (abs_nonneg _))
  have hint_w : ∀ j : ℕ, Integrable (fun ω : ℕ → E × U ↦ w j (ω j).1) μ := fun j ↦
    Integrable.of_bound ((hmw j).comp (measurable_fst.comp (measurable_pi_apply j))
      |>.aestronglyMeasurable) Cw (ae_of_all _ fun ω ↦ hbw j (ω j).1)
  have hstep : ∀ j < n,
      (∫ ω, α j * c (ω j) ∂μ) + (∫ ω, w (j + 1) (ω (j + 1)).1 ∂μ) ≤
        α j * lam j + (∫ ω, w j (ω j).1 ∂μ) := by
    intro j hj
    have htower := integral_trajMeasure_mul_state P x₀ V j
      (G := fun _ ↦ (1 : ℝ)) measurable_const (CG := 1) (fun _ ↦ by norm_num)
      (hmw (j + 1)) (hbw (j + 1))
    simp only [one_mul] at htower
    have hint_intw : Integrable (fun ω : ℕ → E × U ↦ ∫ y, w (j + 1) y ∂P (ω j)) μ := by
      have hm_ker : Measurable (fun q : E × U ↦ ∫ y, w (j + 1) y ∂P q) :=
        (((hmw (j + 1)).comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
          (κ := P)).measurable
      refine Integrable.of_bound (hm_ker.comp (measurable_pi_apply j)).aestronglyMeasurable
        (max 0 Cw) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (abs_integral_le_integral_abs).trans
        ((integral_mono ((Integrable.of_bound (hmw (j + 1)).aestronglyMeasurable Cw
          (ae_of_all _ (hbw (j + 1)))).abs) (integrable_const (max 0 Cw))
          (fun y ↦ (hbw (j + 1) y).trans (le_max_right _ _))).trans (by simp))
    have hpt : ∀ ω : ℕ → E × U,
        α j * c (ω j) + (∫ y, w (j + 1) y ∂P (ω j)) ≤ α j * lam j + w j (ω j).1 := fun ω ↦ by
      have := hbell j hj (ω j).1 (ω j).2
      linarith
    have hint_le := integral_mono ((hint_c j).add hint_intw)
      ((integrable_const (α j * lam j)).add (hint_w j)) hpt
    simp only [Pi.add_apply] at hint_le
    rw [integral_add (hint_c j) hint_intw,
      integral_add (integrable_const (α j * lam j)) (hint_w j),
      integral_const] at hint_le
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hint_le
    linarith
  have hsum_step :
      (∑ j ∈ Finset.range n, ∫ ω, α j * c (ω j) ∂μ) +
        (∑ j ∈ Finset.range n, ∫ ω, w (j + 1) (ω (j + 1)).1 ∂μ) ≤
      (∑ j ∈ Finset.range n, α j * lam j) +
        (∑ j ∈ Finset.range n, ∫ ω, w j (ω j).1 ∂μ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj ↦ hstep j (Finset.mem_range.mp hj)
  have htele :
      (∑ j ∈ Finset.range n, ∫ ω, w (j + 1) (ω (j + 1)).1 ∂μ) -
        (∑ j ∈ Finset.range n, ∫ ω, w j (ω j).1 ∂μ) =
      (∫ ω, w n (ω n).1 ∂μ) - w 0 x₀ := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun j ↦ ∫ ω, w j (ω j).1 ∂μ) n,
      integral_trajMeasure_state_zero P x₀ V (hmw 0)]
  rw [integral_finset_sum_real _ (fun j _ ↦ hint_c j)]
  linarith

/-- Trajectory reward identity along a Markov strategy `AdmissibleStrategy.ofMarkov k u hu`. -/
lemma integral_sum_weighted_reward_eq_ofMarkov {P : Kernel (E × U) E} [IsMarkovKernel P]
    (c : (E × U) →ᵇ ℝ) (α lam : ℕ → ℝ) (w : ℕ → E → ℝ)
    (hmw : ∀ j, Measurable (w j)) {Cw : ℝ} (hbw : ∀ j x, |w j x| ≤ Cw)
    (k n : ℕ) (u : ℕ → E → U) (hu : ∀ i, Measurable (u i))
    (hbell : ∀ j < n, ∀ x : E,
      α j * (c (x, u (k + j) x) - lam j) + ∫ y, w (j + 1) y ∂P (x, u (k + j) x) = w j x)
    (x₀ : E) :
    ∫ ω, ∑ j ∈ Finset.range n, α j * c (ω j)
      ∂trajMeasure P x₀ (AdmissibleStrategy.ofMarkov k u hu) =
      (∑ j ∈ Finset.range n, α j * lam j) + w 0 x₀ -
        ∫ ω, w n (ω n).1 ∂trajMeasure P x₀ (AdmissibleStrategy.ofMarkov k u hu) := by
  let V := AdmissibleStrategy.ofMarkov k u hu
  let μ := trajMeasure P x₀ V
  have hint_c : ∀ j : ℕ, Integrable (fun ω : ℕ → E × U ↦ α j * c (ω j)) μ := fun j ↦
    Integrable.of_bound ((c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
      |>.aestronglyMeasurable) (|α j| * ‖c‖) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (abs_nonneg _))
  have hint_w : ∀ j : ℕ, Integrable (fun ω : ℕ → E × U ↦ w j (ω j).1) μ := fun j ↦
    Integrable.of_bound ((hmw j).comp (measurable_fst.comp (measurable_pi_apply j))
      |>.aestronglyMeasurable) Cw (ae_of_all _ fun ω ↦ hbw j (ω j).1)
  have hstep : ∀ j < n,
      (∫ ω, α j * c (ω j) ∂μ) + (∫ ω, w (j + 1) (ω (j + 1)).1 ∂μ) =
        α j * lam j + (∫ ω, w j (ω j).1 ∂μ) := by
    intro j hj
    have htower := integral_trajMeasure_mul_state P x₀ V j
      (G := fun _ ↦ (1 : ℝ)) measurable_const (CG := 1) (fun _ ↦ by norm_num)
      (hmw (j + 1)) (hbw (j + 1))
    simp only [one_mul] at htower
    have hint_intw : Integrable (fun ω : ℕ → E × U ↦ ∫ y, w (j + 1) y ∂P (ω j)) μ := by
      have hm_ker : Measurable (fun q : E × U ↦ ∫ y, w (j + 1) y ∂P q) :=
        (((hmw (j + 1)).comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
          (κ := P)).measurable
      refine Integrable.of_bound (hm_ker.comp (measurable_pi_apply j)).aestronglyMeasurable
        (max 0 Cw) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (abs_integral_le_integral_abs).trans
        ((integral_mono ((Integrable.of_bound (hmw (j + 1)).aestronglyMeasurable Cw
          (ae_of_all _ (hbw (j + 1)))).abs) (integrable_const (max 0 Cw))
          (fun y ↦ (hbw (j + 1) y).trans (le_max_right _ _))).trans (by simp))
    have hae_act := trajMeasure_ae_ofMarkov P x₀ k u hu j
    have hae_eq : ∀ᵐ ω ∂μ,
        α j * c (ω j) + (∫ y, w (j + 1) y ∂P (ω j)) = α j * lam j + w j (ω j).1 := by
      filter_upwards [hae_act] with ω hact
      have hq : ω j = ((ω j).1, u (k + j) (ω j).1) := Prod.ext rfl hact
      rw [hq]
      linarith [hbell j hj (ω j).1]
    have hint_eq := integral_congr_ae hae_eq
    rw [integral_add (hint_c j) hint_intw,
      integral_add (integrable_const (α j * lam j)) (hint_w j),
      integral_const] at hint_eq
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hint_eq
    linarith
  have hsum_step :
      (∑ j ∈ Finset.range n, ∫ ω, α j * c (ω j) ∂μ) +
        (∑ j ∈ Finset.range n, ∫ ω, w (j + 1) (ω (j + 1)).1 ∂μ) =
      (∑ j ∈ Finset.range n, α j * lam j) +
        (∑ j ∈ Finset.range n, ∫ ω, w j (ω j).1 ∂μ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ hstep j (Finset.mem_range.mp hj)
  have htele :
      (∑ j ∈ Finset.range n, ∫ ω, w (j + 1) (ω (j + 1)).1 ∂μ) -
        (∑ j ∈ Finset.range n, ∫ ω, w j (ω j).1 ∂μ) =
      (∫ ω, w n (ω n).1 ∂μ) - w 0 x₀ := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun j ↦ ∫ ω, w j (ω j).1 ∂μ) n,
      integral_trajMeasure_state_zero P x₀ V (hmw 0)]
  rw [integral_finset_sum_real _ (fun j _ ↦ hint_c j)]
  linarith

omit [MeasurableSingletonClass E] in
/-- Uniform bound on normalized partial discounted rewards along any strategy `V`. -/
lemma abs_normalized_avgDiscountedReward_le {P : Kernel (E × U) E} [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (k : ℕ) (x : E) (V : AdmissibleStrategy E U) (n : ℕ) :
    |(discountPartialSum φ k n)⁻¹ *
      ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V| ≤ ‖c‖ := by
  have hint_c : ∀ j : ℕ, Integrable (fun ω : ℕ → E × U ↦ φ (k + j) * c (ω j))
      (trajMeasure P x V) := fun j ↦
    Integrable.of_bound ((c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
      |>.aestronglyMeasurable) (φ (k + j) * ‖c‖) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ.nonneg _)]
        exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (hφ.nonneg _))
  have hsum_int : ∀ m : ℕ,
      Integrable (fun ω : ℕ → E × U ↦ ∑ j ∈ Finset.range m, φ (k + j) * c (ω j))
        (trajMeasure P x V) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have heq : (fun ω : ℕ → E × U ↦ ∑ j ∈ Finset.range (m + 1), φ (k + j) * c (ω j)) =
          (fun ω ↦ ∑ j ∈ Finset.range m, φ (k + j) * c (ω j)) +
            fun ω ↦ φ (k + m) * c (ω m) := by
        ext ω; rw [Finset.sum_range_succ]; rfl
      rw [heq]
      exact ih.add (hint_c m)
  have hsum_phi : ∀ m : ℕ, ∑ j ∈ Finset.range m, φ (k + j) = discountPartialSum φ k m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, discountPartialSum_succ, Nat.add_comm k m]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [norm_nonneg c]
  have hpos := hφ.partialSum_pos k hn
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos]
  calc
    |∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V|
      ≤ ∫ ω, |∑ j ∈ Finset.range n, φ (k + j) * c (ω j)| ∂trajMeasure P x V :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℕ → E × U, discountPartialSum φ k n * ‖c‖ ∂trajMeasure P x V := by
        refine integral_mono (hsum_int n).abs (integrable_const _) fun ω ↦ ?_
        calc
          |∑ j ∈ Finset.range n, φ (k + j) * c (ω j)|
            ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range n, φ (k + j) * ‖c‖ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hφ.nonneg _)]
              exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (hφ.nonneg _)
          _ = (∑ j ∈ Finset.range n, φ (k + j)) * ‖c‖ := (Finset.sum_mul _ _ _).symm
          _ = discountPartialSum φ k n * ‖c‖ := by rw [hsum_phi n]
    _ = discountPartialSum φ k n * ‖c‖ := by simp

end Telescoping

/-! ### 3. Theorem 1 (`\label{thm1}`): Discounted Bellman Equation -/

section Theorem1

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [Nonempty E] [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]

/-- **Theorem 1** (`Ge.tex`, `\label{thm1}`): Under `(A.1)` and `(A.2)`, there exist bounded
continuous functions $w(i, \cdot) \in C_b(E)$, a real sequence $(\lambda(i))_{i \in \mathbb{N}}$,
and Borel measurable selectors $(\hat{u}_i)_{i \in \mathbb{N}}$ solving the discounted Bellman
equation `\eqref{B1}` at all $i \in \mathbb{N}$, such that for all $k \in \mathbb{N}$ and
$x \in E$,
$$v^g(k, x) = J_{k,x}^g(\hat{V}) = \liminf_{n\to\infty}
  \frac{\sum_{i=k}^{n+k-1} \lambda(i)\phi(i)}{\sum_{i=k}^{n+k-1} \phi(i)}$$
independent of $k$ and $x$, where $\hat{V} = (\hat{u}_k(X_0), \hat{u}_{k+1}(X_1), \dots)$. -/
theorem thm1 [MeasurableSingletonClass E] [BorelSpace U] {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (hA2 : SatisfiesA2 P)
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) :
    ∃ (w : ℕ → E →ᵇ ℝ) (lam : ℕ → ℝ) (u_hat : ℕ → E → U) (hu_hat : ∀ i, Measurable (u_hat i)),
      (∃ Cw : ℝ, ∀ i x, |w i x| ≤ Cw) ∧
      (∀ i x, w i x = ⨆ a : U, (φ i * (c (x, a) - lam i) + ∫ y, w (i + 1) y ∂P (x, a))) ∧
      (∀ i x, w i x = φ i * (c (x, u_hat i x) - lam i) + ∫ y, w (i + 1) y ∂P (x, u_hat i x)) ∧
      (∀ (k : ℕ) (x : E),
        avgDiscountedValue P φ c k x =
          avgDiscountedReward P φ c k x (AdmissibleStrategy.ofMarkov k u_hat hu_hat) ∧
        avgDiscountedValue P φ c k x =
          liminf (fun n : ℕ ↦ (discountPartialSum φ k n)⁻¹ *
            ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)) atTop) := by
  have hcontr := contractingWith_bellmanDiscountOp hA1 hA2 hφ c
  let w_star : TimeSpanBCF E := hcontr.fixedPoint (bellmanDiscountOp P hφ c hA2)
  have hfix : bellmanDiscountOp P hφ c hA2 w_star = w_star :=
    hcontr.fixedPoint_isFixedPt
  let lam : ℕ → ℝ := fun i ↦
    (bellmanDiscountSlice P hφ c hA2 w_star i (Classical.arbitrary E)) / φ i
  have hlam_mul : ∀ i : ℕ,
      lam i * φ i = bellmanDiscountSlice P hφ c hA2 w_star i (Classical.arbitrary E) := fun i ↦
    div_mul_cancel₀ _ (ne_of_gt (hφ.pos i))
  have hbell_sup : ∀ (i : ℕ) (x : E),
      w_star.toSeq i x = ⨆ a : U,
        (φ i * (c (x, a) - lam i) + ∫ y, w_star.toSeq (i + 1) y ∂P (x, a)) := by
    intro i x
    have hfix_ix : (bellmanDiscountOp P hφ c hA2 w_star).toSeq i x = w_star.toSeq i x :=
      congrArg (fun z : TimeSpanBCF E ↦ z.toSeq i x) hfix
    have hraw : w_star.toSeq i x =
        bellmanDiscountSlice P hφ c hA2 w_star i x - lam i * φ i := by
      rw [← hfix_ix, hlam_mul]
      rfl
    have hbdd_stage :
        BddAbove (Set.range fun a : U ↦ bellmanDiscountStage P φ c w_star i (x, a)) := by
      have hc_a : Continuous (fun a : U ↦ bellmanDiscountStage P φ c w_star i (x, a)) :=
        (continuous_bellmanDiscountStage hA2 φ c w_star i).comp
          (continuous_const.prodMk continuous_id)
      simpa using isCompact_univ.bddAbove_image hc_a.continuousOn
    have hshift : (⨆ a : U, (φ i * (c (x, a) - lam i) + ∫ y, w_star.toSeq (i + 1) y ∂P (x, a))) =
        bellmanDiscountSlice P hφ c hA2 w_star i x - lam i * φ i := by
      have heq_fn : (fun a : U ↦ φ i * (c (x, a) - lam i) + ∫ y, w_star.toSeq (i + 1) y ∂P (x, a)) =
          fun a : U ↦ bellmanDiscountStage P φ c w_star i (x, a) - lam i * φ i := by
        ext a; unfold bellmanDiscountStage; ring
      rw [heq_fn]
      exact iSup_sub_const hbdd_stage (lam i * φ i)
    exact hraw.trans hshift.symm
  have hsel : ∀ i : ℕ, ∃ u : E → U, Measurable u ∧ ∀ x : E,
      bellmanDiscountStage P φ c w_star i (x, u x) =
        ⨆ a : U, bellmanDiscountStage P φ c w_star i (x, a) := fun i ↦
    exists_measurable_argmax_compact (continuous_bellmanDiscountStage hA2 φ c w_star i)
  let u_hat : ℕ → E → U := fun i ↦ (hsel i).choose
  have hu_meas : ∀ i : ℕ, Measurable (u_hat i) := fun i ↦ (hsel i).choose_spec.1
  have hbell_att : ∀ (i : ℕ) (x : E),
      w_star.toSeq i x =
        φ i * (c (x, u_hat i x) - lam i) + ∫ y, w_star.toSeq (i + 1) y ∂P (x, u_hat i x) := by
    intro i x
    have hfix_ix : (bellmanDiscountOp P hφ c hA2 w_star).toSeq i x = w_star.toSeq i x :=
      congrArg (fun z : TimeSpanBCF E ↦ z.toSeq i x) hfix
    have hraw : w_star.toSeq i x =
        bellmanDiscountSlice P hφ c hA2 w_star i x - lam i * φ i := by
      rw [← hfix_ix, hlam_mul]
      rfl
    have hatt : bellmanDiscountSlice P hφ c hA2 w_star i x =
        bellmanDiscountStage P φ c w_star i (x, u_hat i x) :=
      ((hsel i).choose_spec.2 x).symm
    rw [hraw, hatt]
    unfold bellmanDiscountStage
    ring
  refine ⟨w_star.toSeq, lam, u_hat, hu_meas,
    ⟨w_star.spanSupNorm, fun i x ↦ (w_star.toSeq i).norm_coe_le_norm x |>.trans
      (w_star.norm_toSeq_le_spanSupNorm i)⟩,
    hbell_sup, hbell_att, ?_⟩
  intro k x
  have : Nonempty (AdmissibleStrategy E U) := ⟨AdmissibleStrategy.ofMarkov k u_hat hu_meas⟩
  let Cw := w_star.spanSupNorm
  have hCw0 : 0 ≤ Cw := w_star.spanSupNorm_nonneg
  have hbw : ∀ j y, |w_star.toSeq (k + j) y| ≤ Cw := fun j y ↦
    (w_star.toSeq (k + j)).norm_coe_le_norm y |>.trans (w_star.norm_toSeq_le_spanSupNorm (k + j))
  have hint_w_bd : ∀ (V : AdmissibleStrategy E U) (m : ℕ),
      |∫ ω, w_star.toSeq (k + m) (ω m).1 ∂trajMeasure P x V| ≤ Cw := fun V m ↦
    (abs_integral_le_integral_abs).trans
      ((integral_mono (Integrable.of_bound
        ((w_star.toSeq (k + m)).continuous.measurable.comp
          (measurable_fst.comp (measurable_pi_apply _))).aestronglyMeasurable
        Cw (ae_of_all _ fun ω ↦ hbw m (ω m).1)).abs
        (integrable_const Cw) (fun ω ↦ hbw m (ω m).1)).trans (by simp))
  let L : ℝ := liminf (fun n : ℕ ↦ (discountPartialSum φ k n)⁻¹ *
    ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)) atTop
  let B : ℝ := ‖c‖ + 2 * Cw * (φ k)⁻¹
  have hB_lam : ∀ n : ℕ,
      |(discountPartialSum φ k n)⁻¹ * ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)| ≤ B := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [discountPartialSum_zero, inv_zero, zero_mul, abs_zero]
      have h1 : 0 ≤ ‖c‖ := norm_nonneg c
      have h2 : 0 ≤ 2 * Cw * (φ k)⁻¹ :=
        mul_nonneg (mul_nonneg zero_le_two hCw0) (inv_nonneg.mpr (hφ.pos k).le)
      linarith
    have hpos := hφ.partialSum_pos k hn
    have hsum_ge : φ k ≤ discountPartialSum φ k n := by
      have h1 : discountPartialSum φ k 1 ≤ discountPartialSum φ k n := hφ.partialSum_mono k hn
      rwa [discountPartialSum_one] at h1
    have htele_eq := integral_sum_weighted_reward_eq_ofMarkov (P := P) c (fun j ↦ φ (k + j))
      (fun j ↦ lam (k + j)) (fun j ↦ w_star.toSeq (k + j))
      (fun j ↦ (w_star.toSeq (k + j)).continuous.measurable) hbw k n u_hat hu_meas
      (fun j _ y ↦ by simpa [Nat.add_assoc] using (hbell_att (k + j) y).symm) x
    have hc_bd := abs_normalized_avgDiscountedReward_le (P := P) hφ c k x
      (AdmissibleStrategy.ofMarkov k u_hat hu_meas) n
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)] at hc_bd ⊢
    have hdiff_bd : |∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)| ≤
        |∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
          ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)| + 2 * Cw := by
      have h_eq : ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j) =
          (∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
            ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)) -
          (w_star.toSeq (k + 0)) x +
          ∫ ω, (w_star.toSeq (k + n)) (ω n).1
            ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas) := by linarith
      rw [h_eq]
      calc
        |(∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
            ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)) -
          (w_star.toSeq (k + 0)) x +
          ∫ ω, (w_star.toSeq (k + n)) (ω n).1
            ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)|
          ≤ |(∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
              ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)) -
            (w_star.toSeq (k + 0)) x| +
            |∫ ω, (w_star.toSeq (k + n)) (ω n).1
              ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)| := abs_add_le _ _
        _ ≤ |∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
              ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)| +
            |(w_star.toSeq (k + 0)) x| +
            |∫ ω, (w_star.toSeq (k + n)) (ω n).1
              ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)| :=
            add_le_add_left (abs_sub _ _) _
        _ ≤ |∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
              ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)| + 2 * Cw := by
            linarith [hbw 0 x, hint_w_bd (AdmissibleStrategy.ofMarkov k u_hat hu_meas) n]
    have hinv_le : (discountPartialSum φ k n)⁻¹ ≤ (φ k)⁻¹ :=
      inv_anti₀ (hφ.pos k) hsum_ge
    calc
      (discountPartialSum φ k n)⁻¹ * |∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)|
        ≤ (discountPartialSum φ k n)⁻¹ *
            (|∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
              ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)| + 2 * Cw) :=
          mul_le_mul_of_nonneg_left hdiff_bd (inv_nonneg.mpr hpos.le)
      _ = (discountPartialSum φ k n)⁻¹ *
            |∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
              ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)| +
            2 * Cw * (discountPartialSum φ k n)⁻¹ := by ring
      _ ≤ ‖c‖ + 2 * Cw * (φ k)⁻¹ := by gcongr
  have hB_rew : ∀ V : AdmissibleStrategy E U, ∀ n : ℕ,
      |(discountPartialSum φ k n)⁻¹ *
        ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V| ≤ B := by
    intro V n
    refine (abs_normalized_avgDiscountedReward_le hφ c k x V n).trans ?_
    have : 0 ≤ 2 * Cw * (φ k)⁻¹ := by positivity [hφ.pos k]
    linarith
  have h_all_le : ∀ V : AdmissibleStrategy E U, avgDiscountedReward P φ c k x V ≤ L := by
    intro V
    refine liminf_le_liminf_of_eventually_le_add (hB_rew V) hB_lam
      (tendsto_const_mul_inv_of_tendsto_atTop (hφ.tendsto_partialSum_atTop k) (2 * Cw)) ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hpos := hφ.partialSum_pos k hn
    have htele := integral_sum_weighted_reward_le (P := P) c (fun j ↦ φ (k + j))
      (fun j ↦ lam (k + j)) (fun j ↦ w_star.toSeq (k + j))
      (fun j ↦ (w_star.toSeq (k + j)).continuous.measurable) hbw n (fun j _ y a ↦ ?_) x V
    · have h0 := (abs_le.mp (hbw 0 x)).2
      have hn' := (abs_le.mp (hint_w_bd V n)).1
      calc
        (discountPartialSum φ k n)⁻¹ *
            ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V
          ≤ (discountPartialSum φ k n)⁻¹ *
              ((∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)) + 2 * Cw) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpos.le)
        _ = (discountPartialSum φ k n)⁻¹ * (∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)) +
              (2 * Cw) * (discountPartialSum φ k n)⁻¹ := by ring
    · have hsup := hbell_sup (k + j) y
      have hbdd_a : BddAbove (Set.range fun b : U ↦
          φ (k + j) * (c (y, b) - lam (k + j)) + ∫ z, w_star.toSeq (k + j + 1) z ∂P (y, b)) := by
        have hc_a : Continuous (fun b : U ↦
            φ (k + j) * (c (y, b) - lam (k + j)) + ∫ z, w_star.toSeq (k + j + 1) z ∂P (y, b)) :=
          (continuous_const.mul ((c.continuous.comp (continuous_const.prodMk continuous_id)).sub
            continuous_const)).add ((hA2 (w_star.toSeq (k + j + 1))).comp
            (continuous_const.prodMk continuous_id))
        simpa using isCompact_univ.bddAbove_image hc_a.continuousOn
      have hle_sup := le_ciSup hbdd_a a
      rw [← hsup] at hle_sup
      simpa [Nat.add_assoc] using hle_sup
  have h_opt_eq :
      avgDiscountedReward P φ c k x (AdmissibleStrategy.ofMarkov k u_hat hu_meas) = L := by
    refine liminf_eq_liminf_of_eventually_abs_sub_le
      (hB_rew (AdmissibleStrategy.ofMarkov k u_hat hu_meas)) hB_lam
      (tendsto_const_mul_inv_of_tendsto_atTop (hφ.tendsto_partialSum_atTop k) (2 * Cw)) ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hpos := hφ.partialSum_pos k hn
    have htele := integral_sum_weighted_reward_eq_ofMarkov (P := P) c (fun j ↦ φ (k + j))
      (fun j ↦ lam (k + j)) (fun j ↦ w_star.toSeq (k + j))
      (fun j ↦ (w_star.toSeq (k + j)).continuous.measurable) hbw k n u_hat hu_meas
      (fun j _ y ↦ by simpa [Nat.add_assoc] using (hbell_att (k + j) y).symm) x
    have h0 := abs_le.mp (hbw 0 x)
    have hn' := abs_le.mp (hint_w_bd (AdmissibleStrategy.ofMarkov k u_hat hu_meas) n)
    have hdiff_eq :
        (discountPartialSum φ k n)⁻¹ *
          ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
            ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas) -
        (discountPartialSum φ k n)⁻¹ * ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j) =
        (discountPartialSum φ k n)⁻¹ *
          (w_star.toSeq (k + 0) x -
            ∫ ω, w_star.toSeq (k + n) (ω n).1
              ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)) := by
      rw [htele]
      ring
    rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hpos.le)
    rw [abs_le]
    constructor <;> linarith
  have hval_eq : avgDiscountedValue P φ c k x = L := by
    rw [avgDiscountedValue_def]
    refine le_antisymm (ciSup_le h_all_le) ?_
    rw [← h_opt_eq]
    exact le_ciSup ⟨L, by rintro _ ⟨V, rfl⟩; exact h_all_le V⟩
      (AdmissibleStrategy.ofMarkov k u_hat hu_meas)
  exact ⟨hval_eq.trans h_opt_eq.symm, hval_eq⟩

end Theorem1

end Papers.arxiv_2306_14224
