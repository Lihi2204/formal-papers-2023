module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Györfi, Attila Lovas, Miklós
   Rásonyi, "On the strong stability of ergodic iterations", arXiv:2304.04657,
   https://arxiv.org/abs/2304.04657, DOI: https://doi.org/10.1017/jpr.2024.70. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04657.StrongStability

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Contractive Ergodic Iterations and Long-Run Contraction

This module formalizes the contractive strong-stability theory of Section 2 in Györfi, Lovas, and
Rásonyi, *On the strong stability of ergodic iterations* (`arXiv:2304.04657`) under standard Lean
axioms:

- The measurable path-space limit functional `contractivePathLimit`, the induced two-sided
  sliding-block process `contractiveStationarySol`, and the canonical time-zero random
  initialization `contractiveLimit` ($V^*$).
- **Theorem 1** (`isStronglyStable_of_longRunContraction`), proving almost sure
  summability of step differences (`\eqref{**}`), almost sure convergence of negative-start
  iterations $X_0^{(-n)}(0) \to V^*$ (`\eqref{GAP1}`), existence of an ergodic strong stationary
  solution, and strong stability on any real separable Banach space (including
  `EuclideanSpace ℝ (Fin d)`).
- An explicit heavy-tailed counterexample (`not_isStronglyStable_unamended_theorem1`) showing that
  without the positive-log kick integrability $\mathbb{E}[\log^+ |F(0, Z_1)|] < \infty$ used in the
  source proof at line 330, strong stability can fail even for deterministic $1/2$-contractions.
- **Proposition 1** (`isStronglyStable_of_oneStepContraction`) under one-step
  Lipschitz contraction $\mathbb{E}[\log K_{Z_1}] < 0$, together with a two-dimensional
  non-vacuity witness (`exists_prop1_contractive_witness`).

## Main declarations

- `Papers.arxiv_2304_04657.contractivePathLimit`,
  `Papers.arxiv_2304_04657.contractiveStationarySol`,
  `Papers.arxiv_2304_04657.contractiveLimit`.
- `Papers.arxiv_2304_04657.ae_summable_and_tendsto_contractiveLimit`,
  `Papers.arxiv_2304_04657.isStrongIterSolution_contractiveStationarySol`,
  `Papers.arxiv_2304_04657.ae_tendsto_forwardIterRand_contractiveLimit`,
  `Papers.arxiv_2304_04657.isStronglyStable_of_longRunContraction`,
  `Papers.arxiv_2304_04657.isStronglyStable_of_longRunContraction_log_lt_zero`,
  `Papers.arxiv_2304_04657.isStronglyStable_of_longRunContraction_euclidean`.
- `Papers.arxiv_2304_04657.not_isStronglyStable_unamended_theorem1`.
- `Papers.arxiv_2304_04657.isStronglyStable_of_oneStepContraction`,
  `Papers.arxiv_2304_04657.isStronglyStable_of_oneStepContraction_map`,
  `Papers.arxiv_2304_04657.isStronglyStable_of_oneStepContraction_log_lt_zero`,
  `Papers.arxiv_2304_04657.exists_prop1_contractive_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.04657`):
- Section 2, Theorem 1 (`\label{gen}`, `\eqref{Cont}`, `\eqref{GAP1}`, `\eqref{**}`, lines
  222–345): `contractivePathLimit`, `contractiveLimit`, `isStronglyStable_of_longRunContraction`.
- Section 2, Proposition 1 (`\label{itthm}`, `\eqref{con}`, lines 348–380):
  `isStronglyStable_of_oneStepContraction`.

## Formalization Notes

In Theorem 1 (`\label{gen}`, lines 228–230), $\mathbb{E}[|F(0, Z_1)|] < \infty$ was commented out
in the statement while line 330 of the proof explicitly uses integrability of
$\lambda \ln^+ |F(0, Z_{-1})|$ for $\lambda > 0$. `not_isStronglyStable_unamended_theorem1` proves
that omitting $\mathbb{E}[\log^+ |F(0, Z_1)|] < \infty$ falsifies Theorem 1 on $\mathbb{R}^1$, and
`isStronglyStable_of_longRunContraction` restores the sharp hypothesis
`Integrable (fun ω ↦ Real.posLog ‖F 0 (Z 1 ω)‖) μ`. See `README.md#formalization-notes`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_04657

section Theorem1LongRunContraction

/-- Path-space limit functional $f(\mathbf{z}) = \lim_{n \to \infty} X_0^{(-n)}(0)(\mathbf{z})$,
evaluating to the limit of negative-start iterations on the Cauchy locus and `0` otherwise. -/
noncomputable def contractivePathLimit {E α : Type*} [NormedAddCommGroup E]
    (F : E → α → E) (z : ℤ → α) : E :=
  Set.indicator
    {w : ℤ → α | CauchySeq (fun n : ℕ ↦ negIter F (fun i (x : ℤ → α) ↦ x i) (-(n : ℤ)) 0 0 w)}
    (fun w ↦ limUnder atTop (fun n : ℕ ↦ negIter F (fun i (x : ℤ → α) ↦ x i) (-(n : ℤ)) 0 0 w)) z

/-- Definitional expansion of `contractivePathLimit`. -/
lemma contractivePathLimit_def {E α : Type*} [NormedAddCommGroup E]
    (F : E → α → E) (z : ℤ → α) :
    contractivePathLimit F z =
      Set.indicator
        {w : ℤ → α | CauchySeq (fun n : ℕ ↦ negIter F (fun i (x : ℤ → α) ↦ x i) (-(n : ℤ)) 0 0 w)}
        (fun w ↦
          limUnder atTop (fun n : ℕ ↦ negIter F (fun i (x : ℤ → α) ↦ x i) (-(n : ℤ)) 0 0 w))
        z := by rfl

/-- On a complete normed group, every Cauchy negative-start trajectory converges to
`contractivePathLimit F z`. -/
theorem tendsto_negIter_contractivePathLimit_of_cauchySeq {E α : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {F : E → α → E} {z : ℤ → α}
    (hc : CauchySeq (fun n : ℕ ↦ negIter F (fun i (x : ℤ → α) ↦ x i) (-(n : ℤ)) 0 0 z)) :
    Tendsto (fun n : ℕ ↦ negIter F (fun i (x : ℤ → α) ↦ x i) (-(n : ℤ)) 0 0 z)
      atTop (𝓝 (contractivePathLimit F z)) := by
  have hmem : z ∈ {w : ℤ → α |
      CauchySeq (fun n : ℕ ↦ negIter F (fun i (x : ℤ → α) ↦ x i) (-(n : ℤ)) 0 0 w)} := hc
  rw [contractivePathLimit_def, indicator_of_mem hmem]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  rwa [hL.limUnder_eq]

/-- Borel measurability of `contractivePathLimit F` on `ℤ → α` whenever `F` is jointly
measurable. -/
theorem measurable_contractivePathLimit {E α : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace α]
    {F : E → α → E} (hF_meas : Measurable (Function.uncurry F)) :
    Measurable (contractivePathLimit F) := by
  let u : ℕ → (ℤ → α) → E :=
    fun n z ↦ negIter F (fun i (x : ℤ → α) ↦ x i) (-(n : ℤ)) 0 0 z
  have hu_meas : ∀ n : ℕ, Measurable (u n) := fun n ↦
    measurable_negIter hF_meas (fun i ↦ measurable_pi_apply i) (-(n : ℤ)) 0 0
  let Cset : Set (ℤ → α) := {z : ℤ → α | CauchySeq (fun n : ℕ ↦ u n z)}
  have hcauchy_eq : Cset =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ (_ : N ≤ m), ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        {z : ℤ → α | dist (u m z) (u n z) < 1 / ((k : ℝ) + 1)} := by
    ext z; simp only [Cset, Metric.cauchySeq_iff, mem_ofPred, mem_iInter, mem_iUnion]
    refine ⟨fun h k ↦ h (1 / ((k : ℝ) + 1)) (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans hk⟩
  have hcauchy_meas : MeasurableSet Cset := by
    rw [hcauchy_eq]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_lt ((hu_meas m).dist (hu_meas n)) measurable_const
  refine measurable_of_tendsto_metrizable (fun n ↦ (hu_meas n).indicator hcauchy_meas)
    (tendsto_pi_nhds.mpr fun z ↦ ?_)
  by_cases hc : z ∈ Cset
  · simpa only [indicator_of_mem hc] using tendsto_negIter_contractivePathLimit_of_cauchySeq hc
  · have h0 : contractivePathLimit F z = 0 := by
      rw [contractivePathLimit_def]; exact indicator_of_notMem hc _
    rw [h0]
    exact tendsto_const_nhds.congr fun n ↦ (indicator_of_notMem hc (u n)).symm

/-- Two-sided sliding-block process $X_i^*(\omega) = f(T^i \mathbf{Z}(\omega))$ induced by
`contractivePathLimit`. -/
noncomputable def contractiveStationarySol {Ω E α : Type*} [NormedAddCommGroup E]
    (F : E → α → E) (Z : ℤ → Ω → α) : ℤ → Ω → E :=
  twoSidedSlidingFactor (contractivePathLimit F) Z

/-- Definitional expansion of `contractiveStationarySol`. -/
lemma contractiveStationarySol_def {Ω E α : Type*} [NormedAddCommGroup E]
    (F : E → α → E) (Z : ℤ → Ω → α) :
    contractiveStationarySol F Z = twoSidedSlidingFactor (contractivePathLimit F) Z := by rfl

@[simp, grind =]
lemma contractiveStationarySol_apply {Ω E α : Type*} [NormedAddCommGroup E]
    (F : E → α → E) (Z : ℤ → Ω → α) (i : ℤ) (ω : Ω) :
    contractiveStationarySol F Z i ω = contractivePathLimit F (twoSidedProcessShift Z i ω) := by
  rfl

/-- Canonical random initialization $V^*(\omega) = f(\mathbf{Z}(\omega))$ at time `0` for
contractive ergodic iterations. -/
noncomputable def contractiveLimit {Ω E α : Type*} [NormedAddCommGroup E]
    (F : E → α → E) (Z : ℤ → Ω → α) (ω : Ω) : E :=
  contractiveStationarySol F Z 0 ω

/-- Definitional expansion of `contractiveLimit`. -/
lemma contractiveLimit_def {Ω E α : Type*} [NormedAddCommGroup E]
    (F : E → α → E) (Z : ℤ → Ω → α) :
    contractiveLimit F Z = contractiveStationarySol F Z 0 := by rfl

@[simp, grind =]
lemma contractiveLimit_apply {Ω E α : Type*} [NormedAddCommGroup E]
    (F : E → α → E) (Z : ℤ → Ω → α) (ω : Ω) :
    contractiveLimit F Z ω = contractivePathLimit F (fun i ↦ Z i ω) := by
  simp [contractiveLimit_def, twoSidedProcessShift_def]

/-- Extended-distance step-difference estimate bounding
`edist (negIter F Z (-n) 0 0 ω) (negIter F Z (-n - 1) 0 0 ω)` by the `n`-step Lipschitz seminorm
times `‖F 0 (Z (-n) ω)‖ₑ`. -/
theorem edist_negIter_sub_one_le {Ω E α : Type*} [NormedAddCommGroup E]
    (F : E → α → E) (Z : ℤ → Ω → α) (n : ℕ) (ω : Ω) :
    edist (negIter F Z (-(n : ℤ)) 0 0 ω) (negIter F Z (-(n : ℤ) - 1) 0 0 ω) ≤
      lipSeminorm (iterSteps F Z (-(n : ℤ)) n ω) * ‖F 0 (Z (-(n : ℤ)) ω)‖ₑ := by
  have hle : -(n : ℤ) ≤ 0 := by omega
  rw [negIter_step_left F Z hle 0 ω]
  have h1 : ∀ v, negIter F Z (-(n : ℤ)) 0 v ω = iterSteps F Z (-(n : ℤ)) n ω v :=
    fun v ↦ by simp [negIter_def, hle]
  rw [h1, h1]
  exact (edist_le_lipSeminorm_mul (iterSteps F Z (-(n : ℤ)) n ω) 0
    (F 0 (Z (-(n : ℤ)) ω))).trans_eq (by rw [edist_zero_left]; rfl)

/-- Real norm step-difference bound when `lipSeminorm (iterSteps F Z (-n) n ω) ≠ ⊤`. -/
theorem norm_negIter_sub_le_toReal_lipSeminorm_mul {Ω E α : Type*} [NormedAddCommGroup E]
    (F : E → α → E) (Z : ℤ → Ω → α) (n : ℕ) (ω : Ω)
    (hfin : lipSeminorm (iterSteps F Z (-(n : ℤ)) n ω) ≠ ⊤) :
    ‖negIter F Z (-(n : ℤ)) 0 0 ω - negIter F Z (-(n : ℤ) - 1) 0 0 ω‖ ≤
      (lipSeminorm (iterSteps F Z (-(n : ℤ)) n ω)).toReal * ‖F 0 (Z (-(n : ℤ)) ω)‖ := by
  have hle : -(n : ℤ) ≤ 0 := by omega
  rw [negIter_step_left F Z hle 0 ω, ← dist_eq_norm]
  have h1 : ∀ v, negIter F Z (-(n : ℤ)) 0 v ω = iterSteps F Z (-(n : ℤ)) n ω v :=
    fun v ↦ by simp [negIter_def, hle]
  rw [h1, h1]
  simpa only [dist_zero_left] using dist_le_toReal_lipSeminorm_mul hfin 0 (F 0 (Z (-(n : ℤ)) ω))

private lemma iterSteps_coord_path {Ω S α : Type*} (F : S → α → S) (Z : ℤ → Ω → α)
    (k : ℤ) (m : ℕ) (ω : Ω) :
    iterSteps F (fun i (x : ℤ → α) ↦ x i) k m (fun i ↦ Z i ω) = iterSteps F Z k m ω := by
  ext v; induction m with
  | zero => simp
  | succ m ih => simp [iterSteps_succ, ih]

private lemma negIter_coord_path {Ω S α : Type*} (F : S → α → S) (Z : ℤ → Ω → α)
    (k n : ℤ) (v : S) (ω : Ω) :
    negIter F (fun i (x : ℤ → α) ↦ x i) k n v (fun i ↦ Z i ω) = negIter F Z k n v ω := by
  by_cases hkn : k ≤ n <;> simp [negIter_def, hkn, iterSteps_coord_path]

private lemma ae_of_ae_twoSidedPathLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {Z : ℤ → Ω → α} (hZ : IsTwoSidedStationaryProcess Z μ) (k : ℤ)
    {P : (ℤ → α) → Prop} (hP : ∀ᵐ z ∂(twoSidedPathLaw μ Z), P z) :
    ∀ᵐ ω ∂μ, P (twoSidedProcessShift Z k ω) := by
  let W : ℤ → Ω → α := fun j ↦ (hZ.aemeasurable (j + k)).mk (Z (j + k))
  have hW_meas : Measurable (fun ω j ↦ W j ω) :=
    Measurable.of_eval fun j ↦ (hZ.aemeasurable (j + k)).measurable_mk
  have hZW : twoSidedProcessShift Z k =ᵐ[μ] (fun ω j ↦ W j ω) :=
    (ae_all_iff.mpr fun j ↦ (hZ.aemeasurable (j + k)).ae_eq_mk).mono fun _ h ↦ funext h
  have hmap : μ.map (fun ω j ↦ W j ω) = twoSidedPathLaw μ Z :=
    (Measure.map_congr hZW.symm).trans (hZ.map_twoSidedProcessShift_eq k)
  have hmp : MeasurePreserving (fun ω j ↦ W j ω) μ (twoSidedPathLaw μ Z) := ⟨hW_meas, hmap⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae hP, hZW] with ω hω heq
  rwa [heq]

private lemma max_erealLog_toReal_zero_eq_posLog {t : ℝ} (ht : 0 ≤ t) :
    max (MeasureTheory.erealLog t).toReal 0 = Real.posLog t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [MeasureTheory.erealLog_zero, Real.posLog_def]
  · rw [MeasureTheory.erealLog_of_pos hpos, EReal.toReal_coe, Real.posLog_def]
    exact max_comm (Real.log t) 0

private lemma toReal_le_exp_of_ennrealLog_div_lt {r : ℝ≥0∞} (hr : r ≠ ⊤) {n : ℕ} (hn : 1 ≤ n)
    {b : ℝ} (h : ennrealLog r / (n : EReal) < (b : EReal)) :
    r.toReal ≤ Real.exp (b * (n : ℝ)) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [(Real.exp_pos _).le]
  · have ht_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [ennrealLog_of_ne_top hr, MeasureTheory.erealLog_of_pos ht_pos,
      show (n : EReal) = ((n : ℝ) : EReal) by simp, ← EReal.coe_div] at h
    exact Real.exp_log ht_pos ▸ Real.exp_le_exp.mpr ((div_lt_iff₀ hn_pos).mp
      (EReal.coe_lt_coe_iff.mp h)).le

private lemma le_exp_of_posLog_div_lt {t : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {b : ℝ} (hb : 0 < b) (h : Real.posLog t / (n : ℝ) < b) :
    t ≤ Real.exp (b * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases ht1 : t ≤ 1
  · exact ht1.trans (Real.one_le_exp (by positivity))
  · push Not at ht1
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hpl : Real.posLog t = Real.log t := by
      change max (0 : ℝ) (Real.log t) = Real.log t
      exact max_eq_right (Real.log_pos ht1).le
    rw [hpl] at h
    exact Real.exp_log ht0 ▸ Real.exp_le_exp.mpr ((div_lt_iff₀ hn_pos).mp h).le

private noncomputable def lipTruncatedStep {E α : Type*} [MetricSpace E] [Zero E]
    (F : E → α → E) (x : E) (a : α) : E :=
  Set.indicator {b : α | lipSeminorm (fun y ↦ F y b) ≠ ⊤} (fun b ↦ F x b) a

private lemma lipTruncatedStep_of_ne_top {E α : Type*} [MetricSpace E] [Zero E]
    {F : E → α → E} {a : α} (ha : lipSeminorm (fun y ↦ F y a) ≠ ⊤) (x : E) :
    lipTruncatedStep F x a = F x a :=
  indicator_of_mem (s := {b : α | lipSeminorm (fun y ↦ F y b) ≠ ⊤}) ha _

private lemma lipTruncatedStep_of_not_ne_top {E α : Type*} [MetricSpace E] [Zero E]
    {F : E → α → E} {a : α} (ha : ¬ lipSeminorm (fun y ↦ F y a) ≠ ⊤) (x : E) :
    lipTruncatedStep F x a = 0 :=
  indicator_of_notMem (s := {b : α | lipSeminorm (fun y ↦ F y b) ≠ ⊤}) ha _

section SeparableBanachContext

variable {Ω E α : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace α]
  {μ : Measure Ω} {F : E → α → E} {Z : ℤ → Ω → α}

/-- Two-sided ergodicity of `contractiveStationarySol F Z` whenever `Z` is two-sided ergodic and
`F` is jointly measurable. -/
theorem isTwoSidedErgodicProcess_contractiveStationarySol
    (hZ : IsTwoSidedErgodicProcess Z μ) (hF_meas : Measurable (Function.uncurry F)) :
    IsTwoSidedErgodicProcess (contractiveStationarySol F Z) μ :=
  contractiveStationarySol_def F Z ▸ hZ.twoSidedSlidingFactor
    (measurable_contractivePathLimit hF_meas)

omit [MeasurableSpace Ω] [CompleteSpace E] in
private lemma measurable_lipSeminorm_step (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ a : α, Continuous fun x ↦ F x a) :
    Measurable (fun a : α ↦ lipSeminorm (fun x ↦ F x a)) :=
  measurable_lipSeminorm hF_cont fun _x ↦ hF_meas.comp (measurable_const.prodMk measurable_id)

omit [MeasurableSpace Ω] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace α] in
private lemma lipSeminorm_iterSteps_lipTruncatedStep_ne_top (W : ℤ → Ω → α) (k : ℤ) (n : ℕ)
    (ω : Ω) : lipSeminorm (iterSteps (lipTruncatedStep F) W k n ω) ≠ ⊤ := by
  induction n with
  | zero =>
    have hid : iterSteps (lipTruncatedStep F) W k 0 ω = id := funext fun _ ↦ by simp
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (hid ▸ lipSeminorm_id_le)
  | succ n ih =>
    have hcomp : iterSteps (lipTruncatedStep F) W k (n + 1) ω =
        (fun x ↦ lipTruncatedStep F x (W (k + n + 1) ω)) ∘
          iterSteps (lipTruncatedStep F) W k n ω :=
      funext fun v ↦ iterSteps_succ _ W k n ω v
    have h1 : lipSeminorm (fun x ↦ lipTruncatedStep F x (W (k + n + 1) ω)) ≠ ⊤ := by
      by_cases ha : lipSeminorm (fun y ↦ F y (W (k + n + 1) ω)) ≠ ⊤
      · rwa [show (fun x ↦ lipTruncatedStep F x _) = _ from
          funext (lipTruncatedStep_of_ne_top ha)]
      · rw [show (fun x ↦ lipTruncatedStep F x _) = fun _ ↦ 0 from
          funext (lipTruncatedStep_of_not_ne_top ha)]; simp
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top h1 ih) (hcomp ▸ lipSeminorm_comp_le _ _)

omit [MeasurableSpace Ω] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace α] in
private lemma iterSteps_eq_of_forall_lipSeminorm_ne_top {W : ℤ → Ω → α} {ω : Ω}
    (hgood : ∀ i : ℤ, lipSeminorm (fun y ↦ F y (W i ω)) ≠ ⊤) (k : ℤ) (n : ℕ) :
    iterSteps (lipTruncatedStep F) W k n ω = iterSteps F W k n ω := by
  ext v; induction n with
  | zero => simp
  | succ n ih =>
    rw [iterSteps_succ, iterSteps_succ, ih, lipTruncatedStep_of_ne_top (hgood (k + n + 1))]

omit [CompleteSpace E] in
private lemma ae_forall_lipSeminorm_ne_top (hZ : IsTwoSidedStationaryProcess Z μ)
    (hF_meas : Measurable (Function.uncurry F)) (hF_cont : ∀ a : α, Continuous fun x ↦ F x a)
    (hlip_ne_top : ∀ᵐ ω ∂μ, lipSeminorm (fun x ↦ F x (Z 1 ω)) ≠ ⊤) :
    ∀ᵐ ω ∂μ, ∀ i : ℤ, lipSeminorm (fun x ↦ F x (Z i ω)) ≠ ⊤ := by
  have hbad : MeasurableSet {a : α | lipSeminorm (fun x ↦ F x a) = ⊤} :=
    (measurableSet_singleton ⊤).preimage (measurable_lipSeminorm_step hF_meas hF_cont)
  rw [ae_all_iff]; intro i
  have h1 : μ ((Z 1) ⁻¹' {a : α | lipSeminorm (fun x ↦ F x a) = ⊤}) = 0 := by
    simpa [ae_iff, not_ne_iff] using hlip_ne_top
  have hi : μ ((Z i) ⁻¹' {a : α | lipSeminorm (fun x ↦ F x a) = ⊤}) = 0 :=
    ((hZ.identDistrib_coord i 1).measure_mem_eq hbad).trans h1
  simpa [ae_iff, not_ne_iff] using hi

omit [CompleteSpace E] in
private lemma ae_path_exponential_contraction [IsProbabilityMeasure μ]
    (hZ : IsTwoSidedErgodicProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ a : α, Continuous fun x ↦ F x a)
    (hlip_ne_top : ∀ᵐ ω ∂μ, lipSeminorm (fun x ↦ F x (Z 1 ω)) ≠ ⊤)
    (hlip_posLog : Integrable (fun ω ↦ Real.posLog (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) μ)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hCont : (∫⁻ ω, ENNReal.ofReal
        (max (ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toReal 0) ∂μ) <
      ∫⁻ ω, (-ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toENNReal ∂μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ z ∂(twoSidedPathLaw μ Z),
      (∀ i : ℤ, lipSeminorm (fun x ↦ F x (z i)) ≠ ⊤) ∧
      (∀ᶠ n : ℕ in atTop,
        (lipSeminorm (iterSteps F (fun i x ↦ x i) (-(n : ℤ)) n z)).toReal ≤
          Real.exp (-a * (n : ℝ))) ∧
      (∀ᶠ n : ℕ in atTop,
        (lipSeminorm (iterSteps F (fun i x ↦ x i) 0 n z)).toReal ≤
          Real.exp (-a * (n : ℝ))) := by
  let ρ := twoSidedPathLaw μ Z
  let coord : ℤ → (ℤ → α) → α := fun i x ↦ x i
  let F' := lipTruncatedStep F
  let H : ℕ → (ℤ → α) → EReal :=
    fun n z ↦ ennrealLog (lipSeminorm (iterSteps F' coord 0 n z))
  have hF'_meas : Measurable (Function.uncurry F') := by
    let S : Set (E × α) := {p : E × α | lipSeminorm (fun y ↦ F y p.2) ≠ ⊤}
    have hS : MeasurableSet S := ((measurableSet_singleton ⊤).compl).preimage
      ((measurable_lipSeminorm_step hF_meas hF_cont).comp measurable_snd)
    have heq : Function.uncurry F' = S.indicator (Function.uncurry F) := by
      ext ⟨x, a⟩
      by_cases ha : lipSeminorm (fun y ↦ F y a) ≠ ⊤
      · have hp : (x, a) ∈ S := ha
        rw [Function.uncurry_apply_pair, indicator_of_mem hp]
        exact lipTruncatedStep_of_ne_top ha x
      · have hp : (x, a) ∉ S := ha
        rw [Function.uncurry_apply_pair, indicator_of_notMem hp]
        exact lipTruncatedStep_of_not_ne_top ha x
    exact heq ▸ hF_meas.indicator hS
  have hF'_cont : ∀ a : α, Continuous fun x ↦ F' x a := fun a ↦ by
    by_cases ha : lipSeminorm (fun y ↦ F y a) ≠ ⊤
    · rw [show (fun x ↦ F' x a) = fun x ↦ F x a from funext (lipTruncatedStep_of_ne_top ha)]
      exact hF_cont a
    · rw [show (fun x ↦ F' x a) = fun _ ↦ 0 from funext (lipTruncatedStep_of_not_ne_top ha)]
      exact continuous_const
  have hH_meas : ∀ ⦃n : ℕ⦄, 1 ≤ n → Measurable (H n) := fun n _ ↦
    measurable_ennrealLog.comp (measurable_lipSeminorm
      (fun z ↦ continuous_iterSteps hF'_cont coord 0 n z)
      (fun x ↦ measurable_iterSteps hF'_meas (fun i ↦ measurable_pi_apply i) 0 n x))
  have hH_nt : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ z : ℤ → α, H n z ≠ ⊤ := fun n _ z ↦ by
    dsimp [H]; rw [ennrealLog_of_ne_top (lipSeminorm_iterSteps_lipTruncatedStep_ne_top coord 0 n z)]
    exact MeasureTheory.erealLog_ne_top _
  have hH1_int : Integrable (fun z ↦ max (H 1 z).toReal 0) ρ := by
    have hm1 : Measurable (fun z : ℤ → α ↦ max (H 1 z).toReal 0) :=
      ((hH_meas le_rfl).ereal_toReal).max measurable_const
    dsimp [ρ]
    rw [twoSidedPathLaw_def, integrable_map_measure hm1.aestronglyMeasurable hZ.aemeasurable_path]
    refine hlip_posLog.congr ?_
    filter_upwards [hlip_ne_top] with ω hω
    have hstep1 : iterSteps F' coord 0 1 (fun i ↦ Z i ω) = fun x ↦ F x (Z 1 ω) := by
      ext x; rw [iterSteps_one]; exact lipTruncatedStep_of_ne_top hω x
    change Real.posLog (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal =
      max (ennrealLog (lipSeminorm (iterSteps F' coord 0 1 (fun i ↦ Z i ω)))).toReal 0
    rw [hstep1, ennrealLog_of_ne_top hω, max_erealLog_toReal_zero_eq_posLog ENNReal.toReal_nonneg]
  have hcoc : IsExtendedSubadditiveCocycle (twoSidedShift α) H ρ := by
    refine IsExtendedSubadditiveCocycle.of_forall_le hH_meas hH_nt hH1_int fun m n _ _ z ↦ ?_
    have hshift : ∀ k : ℕ, iterSteps F' coord (0 + (m : ℤ)) k z =
        iterSteps F' coord 0 k ((twoSidedShift α)^[m] z) := fun k ↦ by
      ext v; induction k with
      | zero => simp
      | succ k ih =>
        rw [iterSteps_succ, iterSteps_succ, ih]
        dsimp only [coord]; rw [twoSidedShift_iterate_apply]; congr 2; omega
    have hsub : lipSeminorm (iterSteps F' coord 0 (m + n) z) ≤
        lipSeminorm (iterSteps F' coord 0 m z) *
          lipSeminorm (iterSteps F' coord 0 n ((twoSidedShift α)^[m] z)) := by
      refine (lipSeminorm_iterSteps_add_le F' coord 0 m n z).trans ?_; rw [hshift n, mul_comm]
    exact (ennrealLog_mono hsub).trans_eq (ennrealLog_mul
      (lipSeminorm_iterSteps_lipTruncatedStep_ne_top coord 0 m z)
      (lipSeminorm_iterSteps_lipTruncatedStep_ne_top coord 0 n _))
  have hgood_ω := ae_forall_lipSeminorm_ne_top hZ.isTwoSidedStationaryProcess hF_meas hF_cont
    hlip_ne_top
  have hgood_ρ : ∀ᵐ z ∂ρ, ∀ i : ℤ, lipSeminorm (fun x ↦ F x (z i)) ≠ ⊤ := by
    have hset : MeasurableSet {z : ℤ → α | ∀ i : ℤ, lipSeminorm (fun x ↦ F x (z i)) ≠ ⊤} := by
      have heq : {z : ℤ → α | ∀ i : ℤ, lipSeminorm (fun x ↦ F x (z i)) ≠ ⊤} =
          ⋂ i : ℤ, (fun z : ℤ → α ↦ z i) ⁻¹' {a : α | lipSeminorm (fun x ↦ F x a) ≠ ⊤} := by
        ext z; simp
      rw [heq]; exact MeasurableSet.iInter fun i ↦
        (((measurableSet_singleton ⊤).compl).preimage
          (measurable_lipSeminorm_step hF_meas hF_cont)).preimage (measurable_pi_apply i)
    dsimp [ρ]; rwa [twoSidedPathLaw_def, ae_map_iff hZ.aemeasurable_path hset]
  have hCont_ρ : (∫⁻ z, ENNReal.ofReal (max (H n₀ z).toReal 0) ∂ρ) <
      ∫⁻ z, (-H n₀ z).toENNReal ∂ρ := by
    have hmp : Measurable (fun z : ℤ → α ↦ ENNReal.ofReal (max (H n₀ z).toReal 0)) :=
      ENNReal.measurable_ofReal.comp (((hcoc.measurable hn₀).ereal_toReal).max measurable_const)
    have hmn : Measurable (fun z : ℤ → α ↦ (-H n₀ z).toENNReal) :=
      (hcoc.measurable hn₀).neg.ereal_toENNReal
    dsimp [ρ]
    rw [twoSidedPathLaw_def, lintegral_map' hmp.aemeasurable hZ.aemeasurable_path,
      lintegral_map' hmn.aemeasurable hZ.aemeasurable_path]
    have hae_eq : ∀ᵐ ω ∂μ,
        H n₀ (fun i ↦ Z i ω) = ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω)) := by
      filter_upwards [hgood_ω] with ω hω
      dsimp [H, F']
      rw [iterSteps_eq_of_forall_lipSeminorm_ne_top (W := coord) (ω := fun i ↦ Z i ω) hω,
        iterSteps_coord_path]
    have hl : (∫⁻ ω, ENNReal.ofReal (max (H n₀ (fun i ↦ Z i ω)).toReal 0) ∂μ) =
        ∫⁻ ω, ENNReal.ofReal
          (max (ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toReal 0) ∂μ :=
      lintegral_congr_ae (hae_eq.mono fun _ h ↦ by dsimp only; rw [h])
    have hr : (∫⁻ ω, (-H n₀ (fun i ↦ Z i ω)).toENNReal ∂μ) =
        ∫⁻ ω, (-ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toENNReal ∂μ :=
      lintegral_congr_ae (hae_eq.mono fun _ h ↦ by dsimp only; rw [h])
    rwa [hl, hr]
  obtain ⟨c, hc_neg, hc_ae⟩ :=
    hZ.ergodic_twoSidedShift.exists_neg_bound_extendedSubadditiveLimit hcoc hn₀ hCont_ρ
  let a : ℝ := -c / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hc_lt : (c : EReal) < ((-a : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by dsimp [a]; linarith)
  refine ⟨a, ha_pos, ?_⟩
  filter_upwards [hgood_ρ, hc_ae,
    ae_tendsto_extendedSubadditiveLimit_reversed
      hZ.isTwoSidedStationaryProcess.measurePreserving_twoSidedShift hcoc,
    ae_tendsto_extendedSubadditiveLimit
      hZ.isTwoSidedStationaryProcess.measurePreserving_twoSidedShift hcoc]
    with z hz_good hz_lim hz_rev hz_fwd
  have hlim_lt : extendedSubadditiveLimit (twoSidedShift α) H ρ z < ((-a : ℝ) : EReal) :=
    lt_of_le_of_lt hz_lim hc_lt
  refine ⟨hz_good, ?_, ?_⟩
  · filter_upwards [hz_rev.eventually (gt_mem_nhds hlim_lt), eventually_ge_atTop 1] with n hn hn1
    have hsymm_eq : iterSteps F coord (-(n : ℤ)) n z =
        iterSteps F' coord 0 n (((twoSidedShift α).symm)^[n] z) := by
      have h1 : ∀ k : ℕ, iterSteps F coord (-(n : ℤ)) k z =
          iterSteps F coord 0 k (((twoSidedShift α).symm)^[n] z) := fun k ↦ by
        ext v; induction k with
        | zero => simp
        | succ k ih =>
          rw [iterSteps_succ, iterSteps_succ, ih]
          dsimp only [coord]; rw [twoSidedShift_symm_iterate_apply]; congr 2; omega
      have hgood_sh : ∀ i : ℤ,
          lipSeminorm (fun y ↦ F y (coord i (((twoSidedShift α).symm)^[n] z))) ≠ ⊤ := fun i ↦ by
        simpa only [coord, twoSidedShift_symm_iterate_apply] using hz_good (i - (n : ℤ))
      exact (h1 n).trans (iterSteps_eq_of_forall_lipSeminorm_ne_top hgood_sh 0 n).symm
    rw [hsymm_eq]
    exact toReal_le_exp_of_ennrealLog_div_lt
      (lipSeminorm_iterSteps_lipTruncatedStep_ne_top coord 0 n _) hn1 hn
  · filter_upwards [hz_fwd.eventually (gt_mem_nhds hlim_lt), eventually_ge_atTop 1] with n hn hn1
    have h0 : iterSteps F coord 0 n z = iterSteps F' coord 0 n z :=
      (iterSteps_eq_of_forall_lipSeminorm_ne_top (W := coord) (ω := z) hz_good 0 n).symm
    rw [h0]
    exact toReal_le_exp_of_ennrealLog_div_lt
      (lipSeminorm_iterSteps_lipTruncatedStep_ne_top coord 0 n _) hn1 hn

omit [CompleteSpace E] in
private lemma ae_path_summable_contractive [IsProbabilityMeasure μ]
    (hZ : IsTwoSidedErgodicProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ a : α, Continuous fun x ↦ F x a)
    (hF0_posLog : Integrable (fun ω ↦ Real.posLog ‖F 0 (Z 1 ω)‖) μ)
    (hlip_ne_top : ∀ᵐ ω ∂μ, lipSeminorm (fun x ↦ F x (Z 1 ω)) ≠ ⊤)
    (hlip_posLog : Integrable (fun ω ↦ Real.posLog (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) μ)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hCont : (∫⁻ ω, ENNReal.ofReal
        (max (ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toReal 0) ∂μ) <
      ∫⁻ ω, (-ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toENNReal ∂μ) :
    ∀ᵐ z ∂(twoSidedPathLaw μ Z),
      Summable (fun n : ℕ ↦
        (lipSeminorm (iterSteps F (fun i x ↦ x i) (-(n : ℤ)) n z)).toReal *
          ‖F 0 (z (-(n : ℤ)))‖) ∧
      Summable (fun n : ℕ ↦
        ‖negIter F (fun i x ↦ x i) (-(n : ℤ)) 0 0 z -
          negIter F (fun i x ↦ x i) (-(n : ℤ) - 1) 0 0 z‖) := by
  let coord : ℤ → (ℤ → α) → α := fun i x ↦ x i
  obtain ⟨a, ha_pos, ha_ae⟩ :=
    ae_path_exponential_contraction hZ hF_meas hF_cont hlip_ne_top hlip_posLog hn₀ hCont
  have hD_meas : Measurable (fun z : ℤ → α ↦ Real.posLog ‖F 0 (z 0)‖) :=
    Real.continuous_posLog.measurable.comp
      ((hF_meas.comp (measurable_const.prodMk (measurable_pi_apply 0))).norm)
  have hD_int : Integrable (fun z : ℤ → α ↦ Real.posLog ‖F 0 (z 0)‖) (twoSidedPathLaw μ Z) := by
    rw [twoSidedPathLaw_def, integrable_map_measure hD_meas.aestronglyMeasurable
      hZ.aemeasurable_path]
    have hφ : Measurable (fun b : α ↦ Real.posLog ‖F 0 b‖) :=
      Real.continuous_posLog.measurable.comp
        ((hF_meas.comp (measurable_const.prodMk measurable_id)).norm)
    exact ((hZ.isTwoSidedStationaryProcess.identDistrib_coord 0 1).comp hφ).integrable_iff.mpr
      hF0_posLog
  have hkick := hZ.isTwoSidedStationaryProcess.measurePreserving_twoSidedShift_symm
    |>.ae_tendsto_posLog_iterate_div_zero (D := fun z : ℤ → α ↦ ‖F 0 (z 0)‖) hD_int
  have ha2_pos : 0 < a / 2 := half_pos ha_pos
  filter_upwards [ha_ae, hkick] with z ⟨hz_good, hz_bwd, _⟩ hz_kick
  have hev_prod : ∀ᶠ n : ℕ in atTop,
      (lipSeminorm (iterSteps F coord (-(n : ℤ)) n z)).toReal * ‖F 0 (z (-(n : ℤ)))‖ ≤
        (Real.exp (-(a / 2))) ^ n := by
    filter_upwards [hz_bwd, hz_kick.eventually (gt_mem_nhds ha2_pos), eventually_ge_atTop 1]
      with n hn_lip hn_k hn1
    have hidx : (((twoSidedShift α).symm)^[n] z) 0 = z (-(n : ℤ)) := by simp
    rw [hidx] at hn_k
    have hk_le := le_exp_of_posLog_div_lt hn1 ha2_pos hn_k
    calc (lipSeminorm (iterSteps F coord (-(n : ℤ)) n z)).toReal * ‖F 0 (z (-(n : ℤ)))‖
        ≤ Real.exp (-a * (n : ℝ)) * Real.exp ((a / 2) * (n : ℝ)) :=
          mul_le_mul hn_lip hk_le (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(a / 2) * (n : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ = (Real.exp (-(a / 2))) ^ n := by rw [← Real.exp_nat_mul]; ring_nf
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_prod
  have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-(a / 2))) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hprod_sum : Summable (fun n : ℕ ↦
      (lipSeminorm (iterSteps F coord (-(n : ℤ)) n z)).toReal * ‖F 0 (z (-(n : ℤ)))‖) :=
    (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
      (fun k ↦ hN (k + N) (Nat.le_add_left N k)) ((summable_nat_add_iff N).mpr hgeom))
  refine ⟨hprod_sum, Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hprod_sum⟩
  have hfin : lipSeminorm (iterSteps F coord (-(n : ℤ)) n z) ≠ ⊤ := by
    rw [← iterSteps_eq_of_forall_lipSeminorm_ne_top (W := coord) (ω := z) hz_good]
    exact lipSeminorm_iterSteps_lipTruncatedStep_ne_top coord _ _ _
  exact norm_negIter_sub_le_toReal_lipSeminorm_mul F coord n z hfin

/-- Almost sure summability of step differences and convergence of `negIter F Z (-n) 0 0 ω` to
`contractiveLimit F Z ω` under long-run contraction and positive-log integrability. -/
theorem ae_summable_and_tendsto_contractiveLimit [IsProbabilityMeasure μ]
    (hZ : IsTwoSidedErgodicProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z : α, Continuous fun x ↦ F x z)
    (hF0_posLog : Integrable (fun ω ↦ Real.posLog ‖F 0 (Z 1 ω)‖) μ)
    (hlip_ne_top : ∀ᵐ ω ∂μ, lipSeminorm (fun x ↦ F x (Z 1 ω)) ≠ ⊤)
    (hlip_posLog : Integrable (fun ω ↦ Real.posLog (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) μ)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hCont : (∫⁻ ω, ENNReal.ofReal
        (max (ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toReal 0) ∂μ) <
      ∫⁻ ω, (-ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toENNReal ∂μ) :
    (∀ᵐ ω ∂μ, Summable (fun n : ℕ ↦
      (lipSeminorm (iterSteps F Z (-(n : ℤ)) n ω)).toReal * ‖F 0 (Z (-(n : ℤ)) ω)‖)) ∧
    (∀ᵐ ω ∂μ, Summable (fun n : ℕ ↦
      ‖negIter F Z (-(n : ℤ)) 0 0 ω - negIter F Z (-(n : ℤ) - 1) 0 0 ω‖)) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ negIter F Z (-(n : ℤ)) 0 0 ω)
      atTop (𝓝 (contractiveLimit F Z ω))) := by
  have hae := ae_of_ae_twoSidedPathLaw hZ.isTwoSidedStationaryProcess 0
    (ae_path_summable_contractive hZ hF_meas hF_cont hF0_posLog hlip_ne_top hlip_posLog hn₀ hCont)
  have hsh0 : ∀ ω, twoSidedProcessShift Z 0 ω = fun i ↦ Z i ω := fun ω ↦ funext fun i ↦ by simp
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hae] with ω ⟨h1, _⟩
    rw [hsh0 ω] at h1; simpa only [iterSteps_coord_path] using h1
  · filter_upwards [hae] with ω ⟨_, h2⟩
    rw [hsh0 ω] at h2; simpa only [negIter_coord_path] using h2
  · filter_upwards [hae] with ω ⟨_, h2⟩
    rw [hsh0 ω] at h2
    have hc : CauchySeq (fun n : ℕ ↦
        negIter F (fun i (x : ℤ → α) ↦ x i) (-(n : ℤ)) 0 0 (fun i ↦ Z i ω)) :=
      cauchySeq_of_dist_le_of_summable _
        (fun n ↦ by rw [dist_eq_norm, show -(((n + 1 : ℕ) : ℤ)) = -(n : ℤ) - 1 by omega]) h2
    simpa only [negIter_coord_path, contractiveLimit_apply] using
      tendsto_negIter_contractivePathLimit_of_cauchySeq hc

/-- Under long-run contraction and positive-log integrability, `contractiveStationarySol F Z` is a
strong stationary solution of `(F, Z)` under `μ`. -/
theorem isStrongIterSolution_contractiveStationarySol [IsProbabilityMeasure μ]
    (hZ : IsTwoSidedErgodicProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z : α, Continuous fun x ↦ F x z)
    (hF0_posLog : Integrable (fun ω ↦ Real.posLog ‖F 0 (Z 1 ω)‖) μ)
    (hlip_ne_top : ∀ᵐ ω ∂μ, lipSeminorm (fun x ↦ F x (Z 1 ω)) ≠ ⊤)
    (hlip_posLog : Integrable (fun ω ↦ Real.posLog (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) μ)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hCont : (∫⁻ ω, ENNReal.ofReal
        (max (ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toReal 0) ∂μ) <
      ∫⁻ ω, (-ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toENNReal ∂μ) :
    IsStrongIterSolution F (contractiveStationarySol F Z) Z μ := by
  have hErg := isTwoSidedErgodicProcess_contractiveStationarySol hZ hF_meas
  rw [isStrongIterSolution_iff]
  refine ⟨hErg.isTwoSidedStationaryProcess, fun i ↦ ?_⟩
  let coord : ℤ → (ℤ → α) → α := fun j x ↦ x j
  have hcauchy_ρ : ∀ᵐ z ∂(twoSidedPathLaw μ Z),
      CauchySeq (fun n : ℕ ↦ negIter F coord (-(n : ℤ)) 0 0 z) := by
    filter_upwards [ae_path_summable_contractive hZ hF_meas hF_cont hF0_posLog hlip_ne_top
      hlip_posLog hn₀ hCont] with z ⟨_, h2⟩
    exact cauchySeq_of_dist_le_of_summable _
      (fun n ↦ by rw [dist_eq_norm, show -(((n + 1 : ℕ) : ℤ)) = -(n : ℤ) - 1 by omega]) h2
  have hrec_ρ : ∀ᵐ z ∂(twoSidedPathLaw μ Z),
      contractivePathLimit F (twoSidedShift α z) = F (contractivePathLimit F z) (z 1) := by
    filter_upwards [hcauchy_ρ,
      hZ.isTwoSidedStationaryProcess.measurePreserving_twoSidedShift.quasiMeasurePreserving.ae
        hcauchy_ρ] with z hz hz_sh
    have ht1 := (tendsto_negIter_contractivePathLimit_of_cauchySeq hz_sh).comp
      (tendsto_add_atTop_nat 1)
    have ht2 := ((hF_cont (z 1)).tendsto (contractivePathLimit F z)).comp
      (tendsto_negIter_contractivePathLimit_of_cauchySeq hz)
    refine tendsto_nhds_unique ht1 (ht2.congr fun n ↦ ?_)
    change F (negIter F coord (-(n : ℤ)) 0 0 z) (z 1) =
      negIter F coord (-(((n + 1 : ℕ) : ℤ))) 0 0 (twoSidedShift α z)
    have hsh : negIter F coord (-(((n + 1 : ℕ) : ℤ))) 0 0 (twoSidedShift α z) =
        negIter F coord (-(n : ℤ)) 1 0 z := by
      have h0 : negIter F coord (-(((n + 1 : ℕ) : ℤ))) 0 0 (twoSidedShift α z) =
          negIter F (fun j (w : ℤ → α) ↦ coord (j + 1) w) (-(((n + 1 : ℕ) : ℤ))) 0 0 z := by
        have hstep : ∀ m : ℕ, iterSteps F coord (-(((n + 1 : ℕ) : ℤ))) m (twoSidedShift α z) 0 =
            iterSteps F (fun j (w : ℤ → α) ↦ coord (j + 1) w) (-(((n + 1 : ℕ) : ℤ))) m z 0 := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [iterSteps_succ, iterSteps_succ, ih]; rfl
        have hle : -(((n + 1 : ℕ) : ℤ)) ≤ 0 := by omega
        rw [negIter_def, negIter_def, ite_eq_left_iff.mpr fun h ↦ (h hle).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
        exact hstep _
      rw [h0, negIter_shift_int]; congr 2; omega
    rw [hsh]
    exact (negIter_succ_of_le F coord (k := -(n : ℤ)) (n := 0) (by omega) 0 z).symm
  filter_upwards [ae_of_ae_twoSidedPathLaw hZ.isTwoSidedStationaryProcess i hrec_ρ] with ω hω
  have hts : twoSidedShift α (twoSidedProcessShift Z i ω) = twoSidedProcessShift Z (i + 1) ω := by
    ext j; simp [twoSidedProcessShift_apply, add_assoc, add_comm 1 i]
  have h1 : twoSidedProcessShift Z i ω 1 = Z (i + 1) ω := by
    simp [twoSidedProcessShift_apply, add_comm 1 i]
  simpa only [contractiveStationarySol_apply, hts, h1] using hω

/-- Under long-run contraction and positive-log integrability,
`forwardIterRand F Z (contractiveLimit F Z)` is ergodic and attracts every initialization
`V : Ω → E` `μ`-almost surely. -/
theorem ae_tendsto_forwardIterRand_contractiveLimit [IsProbabilityMeasure μ]
    (hZ : IsTwoSidedErgodicProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z : α, Continuous fun x ↦ F x z)
    (hF0_posLog : Integrable (fun ω ↦ Real.posLog ‖F 0 (Z 1 ω)‖) μ)
    (hlip_ne_top : ∀ᵐ ω ∂μ, lipSeminorm (fun x ↦ F x (Z 1 ω)) ≠ ⊤)
    (hlip_posLog : Integrable (fun ω ↦ Real.posLog (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) μ)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hCont : (∫⁻ ω, ENNReal.ofReal
        (max (ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toReal 0) ∂μ) <
      ∫⁻ ω, (-ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toENNReal ∂μ) :
    IsErgodicProcess (forwardIterRand F Z (contractiveLimit F Z)) μ ∧
    ∀ V : Ω → E, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦
        forwardIterRand F Z V n ω - forwardIterRand F Z (contractiveLimit F Z) n ω)
        atTop (𝓝 0) := by
  have hSol := isStrongIterSolution_contractiveStationarySol hZ hF_meas hF_cont hF0_posLog
    hlip_ne_top hlip_posLog hn₀ hCont
  have hErg1 : IsErgodicProcess (forwardIterRand F Z (contractiveLimit F Z)) μ :=
    contractiveLimit_def F Z ▸ hSol.isErgodicProcess_forwardIterRand
      (isTwoSidedErgodicProcess_contractiveStationarySol hZ hF_meas)
  refine ⟨hErg1, fun V ↦ ?_⟩
  obtain ⟨a, ha_pos, ha_ae⟩ :=
    ae_path_exponential_contraction hZ hF_meas hF_cont hlip_ne_top hlip_posLog hn₀ hCont
  have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-a * (n : ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const ha_pos))).congr fun _ ↦ by
        simp only [Function.comp_apply]; congr 1; ring
  filter_upwards [ae_of_ae_twoSidedPathLaw hZ.isTwoSidedStationaryProcess 0 ha_ae] with ω
    ⟨hω_good, _, hω_fwd⟩
  have hsh0 : twoSidedProcessShift Z 0 ω = fun i ↦ Z i ω := funext fun i ↦ by simp
  rw [hsh0] at hω_good hω_fwd
  have hfin_ω : ∀ n : ℕ, lipSeminorm (iterSteps F Z 0 n ω) ≠ ⊤ := fun n ↦ by
    rw [← iterSteps_eq_of_forall_lipSeminorm_ne_top (W := Z) (ω := ω) hω_good]
    exact lipSeminorm_iterSteps_lipTruncatedStep_ne_top Z 0 n ω
  have hev_ω : ∀ᶠ n : ℕ in atTop,
      (lipSeminorm (iterSteps F Z 0 n ω)).toReal ≤ Real.exp (-a * (n : ℝ)) := by
    simpa only [iterSteps_coord_path] using hω_fwd
  have hlip_tend : Tendsto (fun n : ℕ ↦ (lipSeminorm (iterSteps F Z 0 n ω)).toReal)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hev_ω
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using hlip_tend.mul_const (dist (V ω) (contractiveLimit F Z ω)))
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [← dist_eq_norm, forwardIterRand_def, forwardIterRand_def, forwardIter_def, forwardIter_def]
  exact dist_le_toReal_lipSeminorm_mul (hfin_ω n) (V ω) (contractiveLimit F Z ω)

/-- Strong stability on a separable complete normed group `E` under multi-step logarithmic
contraction and positive-log integrability of the kick and one-step Lipschitz seminorm. -/
theorem isStronglyStable_of_longRunContraction [IsProbabilityMeasure μ]
    (hZ : IsTwoSidedErgodicProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z : α, Continuous fun x ↦ F x z)
    (hF0_posLog : Integrable (fun ω ↦ Real.posLog ‖F 0 (Z 1 ω)‖) μ)
    (hlip_ne_top : ∀ᵐ ω ∂μ, lipSeminorm (fun x ↦ F x (Z 1 ω)) ≠ ⊤)
    (hlip_posLog : Integrable (fun ω ↦ Real.posLog (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) μ)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hCont : (∫⁻ ω, ENNReal.ofReal
        (max (ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toReal 0) ∂μ) <
      ∫⁻ ω, (-ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toENNReal ∂μ) :
    IsStronglyStable F Z μ := by
  obtain ⟨hErg, hConv⟩ := ae_tendsto_forwardIterRand_contractiveLimit hZ hF_meas hF_cont
    hF0_posLog hlip_ne_top hlip_posLog hn₀ hCont
  exact isStronglyStable_iff_tendsto_sub_zero.mpr ⟨contractiveLimit F Z, hErg, fun V _ ↦ hConv V⟩

/-- Integrable-logarithm specialization of `isStronglyStable_of_longRunContraction` when
`lipSeminorm (iterSteps F Z 0 n₀ ω) ≠ 0` `μ`-a.s. and
`∫ ω, Real.log (lipSeminorm (iterSteps F Z 0 n₀ ω)).toReal ∂μ < 0`. -/
theorem isStronglyStable_of_longRunContraction_log_lt_zero
    [IsProbabilityMeasure μ] (hZ : IsTwoSidedErgodicProcess Z μ)
    (hF_meas : Measurable (Function.uncurry F)) (hF_cont : ∀ z : α, Continuous fun x ↦ F x z)
    (hF0_posLog : Integrable (fun ω ↦ Real.posLog ‖F 0 (Z 1 ω)‖) μ)
    (hlip_ne_top : ∀ᵐ ω ∂μ, lipSeminorm (fun x ↦ F x (Z 1 ω)) ≠ ⊤)
    (hlip_posLog : Integrable (fun ω ↦ Real.posLog (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) μ)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hlip_n₀_ne_zero : ∀ᵐ ω ∂μ, lipSeminorm (iterSteps F Z 0 n₀ ω) ≠ 0)
    (hlog_int : Integrable (fun ω ↦ Real.log (lipSeminorm (iterSteps F Z 0 n₀ ω)).toReal) μ)
    (hlog_neg : ∫ ω, Real.log (lipSeminorm (iterSteps F Z 0 n₀ ω)).toReal ∂μ < 0) :
    IsStronglyStable F Z μ := by
  refine isStronglyStable_of_longRunContraction hZ hF_meas hF_cont hF0_posLog hlip_ne_top
    hlip_posLog hn₀ ?_
  have hfin_n₀ : ∀ᵐ ω ∂μ, lipSeminorm (iterSteps F Z 0 n₀ ω) ≠ ⊤ := by
    filter_upwards [ae_forall_lipSeminorm_ne_top hZ.isTwoSidedStationaryProcess
      hF_meas hF_cont hlip_ne_top] with ω hω
    rw [← iterSteps_eq_of_forall_lipSeminorm_ne_top hω]
    exact lipSeminorm_iterSteps_lipTruncatedStep_ne_top Z 0 n₀ ω
  let gPos : Ω → ℝ := fun ω ↦ max (Real.log (lipSeminorm (iterSteps F Z 0 n₀ ω)).toReal) 0
  let gNeg : Ω → ℝ := fun ω ↦ max (-Real.log (lipSeminorm (iterSteps F Z 0 n₀ ω)).toReal) 0
  have hgPos_int : Integrable gPos μ := hlog_int.pos_part
  have hgNeg_int : Integrable gNeg μ := hlog_int.neg.pos_part
  have hsplit : (fun ω ↦ Real.log (lipSeminorm (iterSteps F Z 0 n₀ ω)).toReal) =
      fun ω ↦ gPos ω - gNeg ω :=
    funext fun _ ↦ (max_zero_sub_max_neg_zero_eq_self _).symm
  have hint_lt : ∫ ω, gPos ω ∂μ < ∫ ω, gNeg ω ∂μ := by
    rw [hsplit, integral_sub hgPos_int hgNeg_int] at hlog_neg; linarith
  have hgNeg_pos : 0 < ∫ ω, gNeg ω ∂μ :=
    (integral_nonneg fun _ ↦ le_max_right _ _).trans_lt hint_lt
  have hae_pos : (fun ω ↦ ENNReal.ofReal
      (max (ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toReal 0)) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (gPos ω) := by
    filter_upwards [hfin_n₀, hlip_n₀_ne_zero] with ω htop hzero
    dsimp only [gPos]
    rw [ennrealLog_of_ne_top htop, MeasureTheory.erealLog_of_pos (ENNReal.toReal_pos hzero htop),
      EReal.toReal_coe]
  have hae_neg : (fun ω ↦ (-ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toENNReal) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (gNeg ω) := by
    filter_upwards [hfin_n₀, hlip_n₀_ne_zero] with ω htop hzero
    dsimp only [gNeg]
    rw [ennrealLog_of_ne_top htop, MeasureTheory.erealLog_of_pos (ENNReal.toReal_pos hzero htop),
      ← EReal.coe_neg, EReal.real_coe_toENNReal, ENNReal.ofReal_max, ENNReal.ofReal_zero,
      max_eq_left (by positivity)]
  rw [lintegral_congr_ae hae_pos, lintegral_congr_ae hae_neg,
    ← ofReal_integral_eq_lintegral_ofReal hgPos_int
      (Eventually.of_forall fun _ ↦ le_max_right _ _),
    ← ofReal_integral_eq_lintegral_ofReal hgNeg_int
      (Eventually.of_forall fun _ ↦ le_max_right _ _)]
  exact (ENNReal.ofReal_lt_ofReal_iff hgNeg_pos).mpr hint_lt

end SeparableBanachContext

/-- Finite-dimensional Euclidean specialization of `isStronglyStable_of_longRunContraction` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isStronglyStable_of_longRunContraction_euclidean {Ω α : Type*} {d : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → α → EuclideanSpace ℝ (Fin d)} {Z : ℤ → Ω → α}
    (hZ : IsTwoSidedErgodicProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z : α, Continuous fun x ↦ F x z)
    (hF0_posLog : Integrable (fun ω ↦ Real.posLog ‖F 0 (Z 1 ω)‖) μ)
    (hlip_ne_top : ∀ᵐ ω ∂μ, lipSeminorm (fun x ↦ F x (Z 1 ω)) ≠ ⊤)
    (hlip_posLog : Integrable (fun ω ↦ Real.posLog (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) μ)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hCont : (∫⁻ ω, ENNReal.ofReal
        (max (ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toReal 0) ∂μ) <
      ∫⁻ ω, (-ennrealLog (lipSeminorm (iterSteps F Z 0 n₀ ω))).toENNReal ∂μ) :
    IsStronglyStable F Z μ :=
  isStronglyStable_of_longRunContraction hZ hF_meas hF_cont hF0_posLog hlip_ne_top hlip_posLog
    hn₀ hCont

end Theorem1LongRunContraction

section Theorem1ErrataCounterexample

/-- Geometric($1/2$) marginal probability measure $\nu = \sum_{m=0}^\infty 2^{-(m+1)} \delta_m$
on `ℕ`. -/
noncomputable def unamendedGeomMeasure : Measure ℕ :=
  Measure.sum (fun m : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (m + 1)) • Measure.dirac m)

/-- Definitional expansion of `unamendedGeomMeasure`. -/
lemma unamendedGeomMeasure_def :
    unamendedGeomMeasure =
      Measure.sum (fun m : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (m + 1)) • Measure.dirac m) := by rfl

/-- `unamendedGeomMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureUnamendedGeomMeasure :
    IsProbabilityMeasure unamendedGeomMeasure where
  measure_univ := by
    rw [unamendedGeomMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, pow_succ, ENNReal.tsum_mul_right,
      ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := ENNReal.sub_half ENNReal.one_ne_top
    rw [hsub, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Product probability measure $\mu = \bigotimes_{i \in \mathbb{Z}} \nu$ on `ℤ → ℕ` for the
heavy-tailed counterexample. -/
noncomputable def unamendedHeavyTailProb : Measure (ℤ → ℕ) :=
  Measure.infinitePi (fun _ : ℤ ↦ unamendedGeomMeasure)

/-- Definitional expansion of `unamendedHeavyTailProb`. -/
lemma unamendedHeavyTailProb_def :
    unamendedHeavyTailProb = Measure.infinitePi (fun _ : ℤ ↦ unamendedGeomMeasure) := by rfl

/-- `unamendedHeavyTailProb` is a probability measure on `ℤ → ℕ`. -/
instance instIsProbabilityMeasureUnamendedHeavyTailProb :
    IsProbabilityMeasure unamendedHeavyTailProb := by
  rw [unamendedHeavyTailProb_def]; infer_instance

/-- Double-exponential heavy-tailed driving sequence $Z_i(\omega) = 2^{2^{\omega_i}}$ on
`ℤ → ℕ`. -/
noncomputable def unamendedHeavyTailDrive (i : ℤ) (ω : ℤ → ℕ) : ℝ :=
  (2 : ℝ) ^ (2 ^ (ω i))

/-- Definitional expansion of `unamendedHeavyTailDrive`. -/
lemma unamendedHeavyTailDrive_def (i : ℤ) (ω : ℤ → ℕ) :
    unamendedHeavyTailDrive i ω = (2 : ℝ) ^ (2 ^ (ω i)) := by rfl

/-- Deterministic $1/2$-contraction step $F(x, z) = \frac{1}{2} x + z e_0$ on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def unamendedCounterexampleStep
    (x : EuclideanSpace ℝ (Fin 1)) (z : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (1 / 2 : ℝ) • x + EuclideanSpace.single 0 z

/-- Definitional expansion of `unamendedCounterexampleStep`. -/
lemma unamendedCounterexampleStep_def (x : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    unamendedCounterexampleStep x z = (1 / 2 : ℝ) • x + EuclideanSpace.single 0 z := by rfl

private lemma lipSeminorm_unamendedCounterexampleStep (z : ℝ) :
    lipSeminorm (fun x ↦ unamendedCounterexampleStep x z) = ENNReal.ofReal (1 / 2) := by
  refine le_antisymm ?_ ?_
  · rw [lipSeminorm_le_iff]; intro x y
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, dist_eq_norm, unamendedCounterexampleStep_def,
      unamendedCounterexampleStep_def, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
  · let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he0_ne : e0 ≠ 0 := fun h ↦ by
      have h0 : e0 0 = 0 := by rw [h]; simp
      simp [e0] at h0
    rw [lipSeminorm_def]
    refine le_iSup₂_of_le e0 0 (le_iSup_of_le he0_ne ?_)
    have hd1 : edist e0 0 = 1 := by simp [e0, edist_dist, dist_eq_norm, PiLp.norm_single]
    have hd2 : edist (unamendedCounterexampleStep e0 z) (unamendedCounterexampleStep 0 z) =
        ENNReal.ofReal (1 / 2) := by
      rw [edist_dist, dist_eq_norm, unamendedCounterexampleStep_def,
        unamendedCounterexampleStep_def, add_sub_add_right_eq_sub, smul_zero, sub_zero,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      simp [e0, PiLp.norm_single]
    rw [hd1, hd2, div_one]

private lemma backwardIter_unamended_coord (v : EuclideanSpace ℝ (Fin 1)) (n : ℕ) (ω : ℤ → ℕ) :
    (backwardIter unamendedCounterexampleStep unamendedHeavyTailDrive v n ω) 0 =
      (1 / 2 : ℝ) ^ n * v 0 +
        ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * unamendedHeavyTailDrive ((k : ℤ) + 1) ω := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [backwardIter_succ, ih, Finset.sum_range_succ, unamendedCounterexampleStep_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte]
    ring

private lemma tsum_unamendedGeomMeasure_tail_eq_top :
    (∑' k : ℕ, unamendedGeomMeasure {m : ℕ | k + 1 ≤ 2 ^ m}) = (⊤ : ℝ≥0∞) := by
  have happly : ∀ k : ℕ, unamendedGeomMeasure {m : ℕ | k + 1 ≤ 2 ^ m} =
      ∑' m : ℕ, Set.indicator {n : ℕ | k + 1 ≤ 2 ^ n}
        (fun n ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)) m := fun k ↦ by
    rw [unamendedGeomMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete]
    refine tsum_congr fun m ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
    by_cases hm : k + 1 ≤ 2 ^ m
    · have hmem : m ∈ {n : ℕ | k + 1 ≤ 2 ^ n} := hm
      rw [indicator_of_mem hmem, indicator_of_mem hmem, Pi.one_apply, mul_one]
    · have hnmem : m ∉ {n : ℕ | k + 1 ≤ 2 ^ n} := hm
      rw [indicator_of_notMem hnmem, indicator_of_notMem hnmem, mul_zero]
  simp_rw [happly]
  rw [tsum_comm]
  have hinner : ∀ m : ℕ, (1 / 2 : ℝ≥0∞) ≤
      ∑' k : ℕ, Set.indicator {n : ℕ | k + 1 ≤ 2 ^ n}
        (fun n ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)) m := fun m ↦ by
    have hsum_le : (∑ k ∈ Finset.range (2 ^ m),
        Set.indicator {n : ℕ | k + 1 ≤ 2 ^ n} (fun n ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)) m) ≤
        ∑' k : ℕ, Set.indicator {n : ℕ | k + 1 ≤ 2 ^ n}
          (fun n ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)) m :=
      sum_le_tsum (Finset.range (2 ^ m))
    have hfin : (∑ k ∈ Finset.range (2 ^ m),
        Set.indicator {n : ℕ | k + 1 ≤ 2 ^ n} (fun n ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)) m) =
        (1 / 2 : ℝ≥0∞) := by
      have hterm : ∀ k ∈ Finset.range (2 ^ m),
          Set.indicator {n : ℕ | k + 1 ≤ 2 ^ n} (fun n ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)) m =
            (1 / 2 : ℝ≥0∞) ^ (m + 1) := fun k hk ↦ by
        have hmem : m ∈ {n : ℕ | k + 1 ≤ 2 ^ n} := Finset.mem_range.mp hk
        exact indicator_of_mem hmem _
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, pow_succ, ← mul_assoc, ← mul_pow, one_div,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
    rwa [hfin] at hsum_le
  have hdiv : (∑' _ : ℕ, (1 / 2 : ℝ≥0∞)) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
  exact top_unique (hdiv ▸ tsum_le_tsum hinner)

private lemma tendsto_measure_zero_of_ae_eventually_not {X : Type*} [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P] {S : ℕ → Set X}
    (hS : ∀ n : ℕ, MeasurableSet (S n)) (hae : ∀ᵐ x ∂P, ∀ᶠ n : ℕ in atTop, x ∉ S n) :
    Tendsto (fun n : ℕ ↦ P (S n)) atTop (𝓝 0) := by
  have hfin : (∫⁻ _ : X, (1 : ℝ≥0∞) ∂P) ≠ ⊤ := by simp
  have hl := tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
    (fun n ↦ measurable_one.indicator (hS n))
    (fun n ↦ Eventually.of_forall fun x ↦ by by_cases hx : x ∈ S n <;> simp [hx])
    hfin
    (hae.mono fun x hx ↦ (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr'
      (hx.mono fun n hn ↦ (indicator_of_notMem hn (1 : X → ℝ≥0∞)).symm))
  simpa only [lintegral_indicator_one (hS _), lintegral_zero] using hl

/-- Heavy-tailed counterexample on `EuclideanSpace ℝ (Fin 1)`: the $1/2$-contractive affine
iteration `unamendedCounterexampleStep` driven by the heavy-tailed i.i.d. ergodic process
`unamendedHeavyTailDrive` satisfies one-step logarithmic contraction and positive-log Lipschitz
integrability when $\mathbb{E}[\log^+ |F(0, Z_1)|] < \infty$ is omitted, yet fails
`IsStronglyStable`. -/
theorem not_isStronglyStable_unamended_theorem1 :
    IsProbabilityMeasure unamendedHeavyTailProb ∧
    IsTwoSidedErgodicProcess unamendedHeavyTailDrive unamendedHeavyTailProb ∧
    Measurable (Function.uncurry unamendedCounterexampleStep) ∧
    (∀ z : ℝ, Continuous fun x ↦ unamendedCounterexampleStep x z) ∧
    (∀ ω : ℤ → ℕ, lipSeminorm
      (fun x ↦ unamendedCounterexampleStep x (unamendedHeavyTailDrive 1 ω)) =
        ENNReal.ofReal (1 / 2)) ∧
    Integrable (fun ω ↦ Real.posLog (lipSeminorm
      fun x ↦ unamendedCounterexampleStep x (unamendedHeavyTailDrive 1 ω)).toReal)
      unamendedHeavyTailProb ∧
    ((∫⁻ ω, ENNReal.ofReal (max (ennrealLog (lipSeminorm
        (iterSteps unamendedCounterexampleStep unamendedHeavyTailDrive 0 1 ω))).toReal 0)
        ∂unamendedHeavyTailProb) <
      ∫⁻ ω, (-ennrealLog (lipSeminorm
        (iterSteps unamendedCounterexampleStep unamendedHeavyTailDrive 0 1 ω))).toENNReal
        ∂unamendedHeavyTailProb) ∧
    ¬ IsStronglyStable unamendedCounterexampleStep unamendedHeavyTailDrive
        unamendedHeavyTailProb := by
  let ν : Measure ℕ := unamendedGeomMeasure
  let μ : Measure (ℤ → ℕ) := unamendedHeavyTailProb
  let Z : ℤ → (ℤ → ℕ) → ℝ := unamendedHeavyTailDrive
  let F : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := unamendedCounterexampleStep
  let ψ : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (2 ^ m)
  have hcoord_indep : iIndepFun (fun (i : ℤ) (ω : ℤ → ℕ) ↦ ω i) μ :=
    iIndepFun_infinitePi (P := fun _ : ℤ ↦ ν) (X := fun _ ↦ id) fun _ ↦ measurable_id
  have hcoord_map : ∀ i : ℤ, μ.map (fun ω : ℤ → ℕ ↦ ω i) = ν := fun i ↦
    Measure.infinitePi_map_eval (fun _ : ℤ ↦ ν) i
  have hZ_meas : ∀ i : ℤ, Measurable (Z i) := fun i ↦
    (measurable_of_countable ψ).comp (measurable_pi_apply i)
  have hZ_indep : iIndepFun Z μ :=
    hcoord_indep.comp (fun _ ↦ ψ) fun _ ↦ measurable_of_countable _
  have hZ_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) μ μ := fun i ↦
    { aemeasurable_fst := (hZ_meas i).aemeasurable
      aemeasurable_snd := (hZ_meas 0).aemeasurable
      map_eq := by
        have hc : ∀ j : ℤ, μ.map (Z j) = ν.map ψ := fun j ↦ by
          change μ.map (ψ ∘ fun ω : ℤ → ℕ ↦ ω j) = ν.map ψ
          rw [← Measure.map_map (measurable_of_countable ψ) (measurable_pi_apply j), hcoord_map j]
        rw [hc i, hc 0] }
  have hZ_erg : IsTwoSidedErgodicProcess Z μ :=
    isTwoSidedErgodicProcess_of_iIndepFun_identDistrib hZ_indep hZ_ident
  have hF_meas : Measurable (Function.uncurry F) := by
    have heq : Function.uncurry F = fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        (1 / 2 : ℝ) • p.1 + p.2 • EuclideanSpace.single 0 (1 : ℝ) := by
      ext ⟨x, z⟩ i; simp [F, unamendedCounterexampleStep_def, PiLp.single_apply]
    rw [heq]; exact (measurable_fst.const_smul (1 / 2 : ℝ)).add (measurable_snd.smul_const _)
  have hF_cont : ∀ z : ℝ, Continuous fun x ↦ F x z := fun z ↦ by
    have heq : (fun x ↦ F x z) = fun x : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) • x + EuclideanSpace.single 0 z :=
      funext fun x ↦ unamendedCounterexampleStep_def x z
    rw [heq]; exact (continuous_id.const_smul (1 / 2 : ℝ)).add continuous_const
  have hposLog_zero : (fun ω : ℤ → ℕ ↦
      Real.posLog (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) = fun _ ↦ 0 :=
    funext fun _ ↦ by
      rw [lipSeminorm_unamendedCounterexampleStep, ENNReal.toReal_ofReal (by norm_num)]
      change max (0 : ℝ) (Real.log (1 / 2)) = 0
      exact max_eq_left (Real.log_nonpos (by norm_num) (by norm_num))
  have hCont1 : (∫⁻ ω, ENNReal.ofReal
      (max (ennrealLog (lipSeminorm (iterSteps F Z 0 1 ω))).toReal 0) ∂μ) <
      ∫⁻ ω, (-ennrealLog (lipSeminorm (iterSteps F Z 0 1 ω))).toENNReal ∂μ := by
    have hstep1 : ∀ ω, lipSeminorm (iterSteps F Z 0 1 ω) = ENNReal.ofReal (1 / 2) := fun ω ↦ by
      rw [show iterSteps F Z 0 1 ω = fun x ↦ F x (Z 1 ω) from
        funext fun v ↦ iterSteps_one F Z 0 ω v]
      exact lipSeminorm_unamendedCounterexampleStep _
    have hln : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hlhs : (∫⁻ ω, ENNReal.ofReal
        (max (ennrealLog (lipSeminorm (iterSteps F Z 0 1 ω))).toReal 0) ∂μ) = 0 :=
      (lintegral_congr fun ω ↦ by
        rw [hstep1 ω, ennrealLog_ofReal (by norm_num), MeasureTheory.erealLog_of_pos (by norm_num),
          EReal.toReal_coe, max_eq_right hln.le, ENNReal.ofReal_zero]).trans lintegral_zero
    have hrhs : (∫⁻ ω, (-ennrealLog (lipSeminorm (iterSteps F Z 0 1 ω))).toENNReal ∂μ) =
        ENNReal.ofReal (-Real.log (1 / 2 : ℝ)) :=
      (lintegral_congr fun ω ↦ by
        rw [hstep1 ω, ennrealLog_ofReal (by norm_num), MeasureTheory.erealLog_of_pos (by norm_num),
          ← EReal.coe_neg, EReal.real_coe_toENNReal]).trans (by simp [μ])
    rw [hlhs, hrhs]; exact ENNReal.ofReal_pos.mpr (by linarith)
  refine ⟨inferInstance, hZ_erg, hF_meas, hF_cont,
    fun _ ↦ lipSeminorm_unamendedCounterexampleStep _, hposLog_zero ▸ integrable_zero _ _ _,
    hCont1, fun hStable ↦ ?_⟩
  obtain ⟨VStar, hErg_V, hConv_V⟩ := isStronglyStable_iff.mp hStable
  let ev : ℕ → Set (ℤ → ℕ) := fun k ↦ {ω | k + 1 ≤ 2 ^ (ω ((k : ℤ) + 1))}
  have hev_meas : ∀ k : ℕ, MeasurableSet (ev k) := fun k ↦
    (MeasurableSet.of_discrete (s := {m : ℕ | k + 1 ≤ 2 ^ m})).preimage
      (measurable_pi_apply ((k : ℤ) + 1))
  have hinj : Function.Injective (fun k : ℕ ↦ ((k : ℤ) + 1)) := fun _ _ h ↦ by dsimp at h; omega
  have hev_indep : iIndepSet ev μ :=
    (ProbabilityTheory.iIndep.iIndepSets' (hcoord_indep.precomp hinj)).iIndepSet_of_mem
      (fun k ↦ MeasurableSpace.measurableSet_comap.mpr
        ⟨{m : ℕ | k + 1 ≤ 2 ^ m}, MeasurableSet.of_discrete, rfl⟩) hev_meas
  have hev_sum : (∑' k : ℕ, μ (ev k)) = ⊤ := by
    have hp : ∀ k : ℕ, μ (ev k) = ν {m : ℕ | k + 1 ≤ 2 ^ m} := fun k ↦ by
      rw [← hcoord_map ((k : ℤ) + 1),
        Measure.map_apply (measurable_pi_apply _) MeasurableSet.of_discrete]; rfl
    simpa only [hp] using tsum_unamendedGeomMeasure_tail_eq_top
  have hio : ∀ᵐ ω ∂μ, ∃ᶠ k : ℕ in atTop, k + 1 ≤ 2 ^ (ω ((k : ℤ) + 1)) := by
    have hlim_eq : limsup ev atTop = ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : N ≤ k), ev k := by
      rw [limsup_eq_iInf_iSup_of_nat]; ext ω; simp
    have hmlim : MeasurableSet (limsup ev atTop) := by
      rw [hlim_eq]
      exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun k ↦
        MeasurableSet.iUnion fun _ ↦ hev_meas k
    have hae_mem : ∀ᵐ ω ∂μ, ω ∈ limsup ev atTop := by
      change μ (limsup ev atTop)ᶜ = 0
      rw [prob_compl_eq_zero_iff hmlim]
      exact ProbabilityTheory.measure_limsup_eq_one hev_meas hev_indep hev_sum
    exact hae_mem.mono fun _ hω ↦ mem_limsup_iff_frequently_mem.mp hω
  have hbwd_mono : ∀ ω : ℤ → ℕ, Monotone (fun n : ℕ ↦ (backwardIter F Z 0 n ω) 0) :=
    fun ω _ _ hab ↦ by
      simp only [F, Z, backwardIter_unamended_coord, PiLp.zero_apply, mul_zero, zero_add]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
        fun _ _ _ ↦ by dsimp [unamendedHeavyTailDrive]; positivity
  have hbwd_div : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (backwardIter F Z 0 n ω) 0) atTop atTop := by
    filter_upwards [hio] with ω hω
    refine tendsto_atTop_atTop_of_monotone (hbwd_mono ω) fun b ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_ge b
    suffices hnat : ∀ m : ℕ, ∃ N : ℕ, (m : ℝ) ≤ (backwardIter F Z 0 N ω) 0 from
      let ⟨N, hN⟩ := hnat M; ⟨N, hM.trans hN⟩
    intro m; induction m with
    | zero => exact ⟨0, by rw [backwardIter_unamended_coord]; simp⟩
    | succ m ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨k, hk_ge, hk_ev⟩ := hω.forall_exists_of_atTop N
      refine ⟨k + 1, ?_⟩
      have hsub := hbwd_mono ω hk_ge
      have hstep : (backwardIter F Z 0 (k + 1) ω) 0 =
          (backwardIter F Z 0 k ω) 0 + (1 / 2 : ℝ) ^ k * Z ((k : ℤ) + 1) ω := by
        simp only [F, Z, backwardIter_unamended_coord, PiLp.zero_apply, mul_zero, zero_add,
          Finset.sum_range_succ]
      have hterm : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ k * Z ((k : ℤ) + 1) ω := by
        dsimp [Z, unamendedHeavyTailDrive]
        have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (2 ^ (ω ((k : ℤ) + 1))) :=
          pow_le_pow_right₀ (by norm_num) hk_ev
        have h1 : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (k + 1) = 2 := by
          rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
        linarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)]
      push_cast; linarith
  have hV_ae : AEMeasurable VStar μ := by simpa using hErg_V.aemeasurable 0
  let W : (ℤ → ℕ) → EuclideanSpace ℝ (Fin 1) := hV_ae.mk VStar
  have hW_meas : Measurable W := hV_ae.measurable_mk
  have hVW : VStar =ᵐ[μ] W := hV_ae.ae_eq_mk
  have hW_stat : IsStationaryProcess (forwardIterRand F Z W) μ :=
    hErg_V.isStationaryProcess.congr_ae fun n ↦
      hVW.mono fun _ h ↦ by simp [F, Z, forwardIterRand_def, h]
  have hConv_0 : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ dist (forwardIter F Z 0 n ω) (forwardIterRand F Z W n ω))
        atTop (𝓝 0) := by
    filter_upwards [hConv_V (fun _ ↦ 0) measurable_const, hVW] with ω hω heq
    exact hω.congr fun _ ↦ by simp [F, Z, forwardIterRand_def, heq]
  have hW_zero : ∀ M : ℝ, μ {ω | (W ω) 0 ≤ M} = 0 := fun M ↦ by
    let A : ℕ → Set (ℤ → ℕ) := fun n ↦ {ω | (backwardIter F Z 0 n ω) 0 ≤ M + 1}
    let B : ℕ → Set (ℤ → ℕ) := fun n ↦
      {ω | 1 ≤ dist (forwardIter F Z 0 n ω) (forwardIterRand F Z W n ω)}
    have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦ measurableSet_le
      ((PiLp.continuous_apply 2 _ 0).measurable.comp
        (measurable_backwardIter hF_meas hZ_meas 0 n)) measurable_const
    have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦ measurableSet_le measurable_const
      ((measurable_forwardIter hF_meas hZ_meas 0 n).dist
        (measurable_forwardIterRand hF_meas hZ_meas hW_meas n))
    have hA_tend : Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0) :=
      tendsto_measure_zero_of_ae_eventually_not hA_meas
        (hbwd_div.mono fun _ hω ↦ (hω.eventually_gt_atTop (M + 1)).mono fun _ hn ↦ not_le_of_gt hn)
    have hB_tend : Tendsto (fun n ↦ μ (B n)) atTop (𝓝 0) :=
      tendsto_measure_zero_of_ae_eventually_not hB_meas
        (hConv_0.mono fun _ hω ↦
          (hω.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hn ↦ not_le_of_gt hn)
    have hle_n : ∀ n, μ {ω | (W ω) 0 ≤ M} ≤ μ (A n) + μ (B n) := fun n ↦ by
      have hm0 : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ M} :=
        measurableSet_le (PiLp.continuous_apply 2 _ 0).measurable measurable_const
      have hm1 : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ M + 1} :=
        measurableSet_le (PiLp.continuous_apply 2 _ 0).measurable measurable_const
      have hY_eq : μ {ω | (W ω) 0 ≤ M} = μ {ω | (forwardIterRand F Z W n ω) 0 ≤ M} := by
        have h0 := ((hW_stat.identDistrib_coord n).measure_mem_eq hm0).symm
        simpa only [Set.preimage, mem_ofPred, forwardIterRand_zero] using h0
      have hfb_eq : μ {ω | (forwardIter F Z 0 n ω) 0 ≤ M + 1} = μ (A n) :=
        (identDistrib_forwardIter_backwardIter hF_meas hZ_indep hZ_ident 0 n).measure_mem_eq hm1
      have hinc : {ω | (forwardIterRand F Z W n ω) 0 ≤ M} ⊆
          {ω | (forwardIter F Z 0 n ω) 0 ≤ M + 1} ∪ B n := fun ω hω ↦ by
        by_cases hb : ω ∈ B n
        · exact Or.inr hb
        · left
          have hlt : dist (forwardIter F Z 0 n ω) (forwardIterRand F Z W n ω) < 1 :=
            lt_of_not_ge hb
          have hcoord : |(forwardIter F Z 0 n ω) 0 - (forwardIterRand F Z W n ω) 0| ≤
              dist (forwardIter F Z 0 n ω) (forwardIterRand F Z W n ω) := by
            rw [dist_eq_norm]
            simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
              PiLp.norm_apply_le (forwardIter F Z 0 n ω - forwardIterRand F Z W n ω) 0
          have h1 := (le_abs_self _).trans (hcoord.trans hlt.le)
          change (forwardIter F Z 0 n ω) 0 ≤ M + 1
          change (forwardIterRand F Z W n ω) 0 ≤ M at hω; linarith
      rw [hY_eq]; exact (measure_mono hinc).trans ((measure_union_le _ _).trans (by rw [hfb_eq]))
    exact nonpos_iff_eq_zero.mp
      (le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using hA_tend.add hB_tend) hle_n)
  have huniv : (Set.univ : Set (ℤ → ℕ)) = ⋃ m : ℕ, {ω | (W ω) 0 ≤ (m : ℝ)} := by
    ext ω; simp only [mem_univ, mem_iUnion, mem_ofPred, true_iff]; exact exists_nat_ge ((W ω) 0)
  have h1_zero : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = μ Set.univ := (measure_univ (μ := μ)).symm
      _ = μ (⋃ m : ℕ, {ω | (W ω) 0 ≤ (m : ℝ)}) := by rw [huniv]
      _ ≤ ∑' m : ℕ, μ {ω | (W ω) 0 ≤ (m : ℝ)} := measure_iUnion_le _
      _ = 0 := by simp [hW_zero]
  exact one_ne_zero (nonpos_iff_eq_zero.mp h1_zero)

end Theorem1ErrataCounterexample

section Proposition1OneStepContraction

private lemma posLog_le_self {t : ℝ} (ht : 0 ≤ t) : Real.posLog t ≤ t := by
  change max 0 (Real.log t) ≤ t
  refine max_le ht ?_
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)

private lemma max_toReal_zero_mono {a b : EReal} (hab : a ≤ b) (hb : b ≠ ⊤) :
    max a.toReal 0 ≤ max b.toReal 0 := by
  rcases eq_bot_or_bot_lt a with rfl | ha_bot
  · simp
  · exact max_le_max_right 0 (EReal.toReal_le_toReal hab ha_bot.ne' hb)

section Prop1General

variable {Ω E α : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : E → α → E} {Z : ℤ → Ω → α}

/-- Strong stability on a separable complete normed group under one-step `K z`-Lipschitz logarithmic
contraction and kick integrability `Integrable (fun ω ↦ ‖F 0 (Z 1 ω)‖) μ`. -/
theorem isStronglyStable_of_oneStepContraction
    (hZ : IsTwoSidedErgodicProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF0 : Integrable (fun ω ↦ ‖F 0 (Z 1 ω)‖) μ)
    {K : α → ℝ} (hK_meas : Measurable K) (hK_nonneg : ∀ z : α, 0 ≤ K z)
    (hF_lip : ∀ x x' : E, ∀ z : α, ‖F x z - F x' z‖ ≤ K z * ‖x - x'‖)
    (hcon : (∫⁻ ω, ENNReal.ofReal (max (MeasureTheory.erealLog (K (Z 1 ω))).toReal 0) ∂μ) <
      ∫⁻ ω, (-MeasureTheory.erealLog (K (Z 1 ω))).toENNReal ∂μ) :
    IsStronglyStable F Z μ := by
  have hlip_le : ∀ z : α, lipSeminorm (fun x ↦ F x z) ≤ ENNReal.ofReal (K z) := fun z ↦ by
    rw [lipSeminorm_le_iff]; intro x y
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (hK_nonneg z), dist_eq_norm, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (hF_lip x y z)
  have hF_cont : ∀ z : α, Continuous fun x ↦ F x z := fun z ↦
    (lipschitzWith_toNNReal_of_lipSeminorm_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlip_le z))).continuous
  have hF0_posLog : Integrable (fun ω ↦ Real.posLog ‖F 0 (Z 1 ω)‖) μ := by
    have hm : AEMeasurable (fun ω ↦ Real.posLog ‖F 0 (Z 1 ω)‖) μ :=
      Real.continuous_posLog.measurable.comp_aemeasurable
        ((hF_meas.comp_aemeasurable (aemeasurable_const.prodMk (hZ.aemeasurable 1))).norm)
    refine hF0.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg Real.posLog_nonneg]; exact posLog_le_self (norm_nonneg _)
  have hK_posLog_int : Integrable (fun ω ↦ Real.posLog (K (Z 1 ω))) μ := by
    have hm : AEMeasurable (fun ω ↦ Real.posLog (K (Z 1 ω))) μ :=
      (Real.continuous_posLog.measurable.comp hK_meas).comp_aemeasurable (hZ.aemeasurable 1)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Real.posLog_nonneg)]
    have heq : (fun ω ↦ ENNReal.ofReal (Real.posLog (K (Z 1 ω)))) =
        fun ω ↦ ENNReal.ofReal (max (MeasureTheory.erealLog (K (Z 1 ω))).toReal 0) :=
      funext fun ω ↦ by rw [max_erealLog_toReal_zero_eq_posLog (hK_nonneg (Z 1 ω))]
    rw [heq]; exact lt_of_lt_of_le hcon le_top
  have hlip_posLog :
      Integrable (fun ω ↦ Real.posLog (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) μ := by
    have hm : AEMeasurable (fun ω ↦ Real.posLog (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal) μ :=
      (Real.continuous_posLog.measurable.comp
        (ENNReal.measurable_toReal.comp (measurable_lipSeminorm_step hF_meas hF_cont)))
        |>.comp_aemeasurable (hZ.aemeasurable 1)
    refine hK_posLog_int.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg Real.posLog_nonneg]
    have hle_r : (lipSeminorm fun x ↦ F x (Z 1 ω)).toReal ≤ K (Z 1 ω) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlip_le (Z 1 ω))).trans_eq
        (ENNReal.toReal_ofReal (hK_nonneg (Z 1 ω)))
    rw [← max_erealLog_toReal_zero_eq_posLog ENNReal.toReal_nonneg,
      ← max_erealLog_toReal_zero_eq_posLog (hK_nonneg (Z 1 ω))]
    exact max_toReal_zero_mono (MeasureTheory.erealLog_mono hle_r) (MeasureTheory.erealLog_ne_top _)
  refine isStronglyStable_of_longRunContraction hZ hF_meas hF_cont hF0_posLog
    (Eventually.of_forall fun ω ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlip_le (Z 1 ω)))
    hlip_posLog (le_rfl : 1 ≤ 1) ?_
  have hlog_le : ∀ ω, ennrealLog (lipSeminorm (iterSteps F Z 0 1 ω)) ≤
      MeasureTheory.erealLog (K (Z 1 ω)) := fun ω ↦ by
    rw [show iterSteps F Z 0 1 ω = fun x ↦ F x (Z 1 ω) from funext fun v ↦ iterSteps_one F Z 0 ω v,
      ← ennrealLog_ofReal (hK_nonneg (Z 1 ω))]
    exact ennrealLog_mono (hlip_le (Z 1 ω))
  have hlhs : (∫⁻ ω, ENNReal.ofReal
      (max (ennrealLog (lipSeminorm (iterSteps F Z 0 1 ω))).toReal 0) ∂μ) ≤
      ∫⁻ ω, ENNReal.ofReal (max (MeasureTheory.erealLog (K (Z 1 ω))).toReal 0) ∂μ :=
    lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
      (max_toReal_zero_mono (hlog_le ω) (MeasureTheory.erealLog_ne_top _))
  have hrhs : (∫⁻ ω, (-MeasureTheory.erealLog (K (Z 1 ω))).toENNReal ∂μ) ≤
      ∫⁻ ω, (-ennrealLog (lipSeminorm (iterSteps F Z 0 1 ω))).toENNReal ∂μ :=
    lintegral_mono fun ω ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hlog_le ω))
  exact (hlhs.trans_lt hcon).trans_le hrhs

/-- Marginal-law formulation of `isStronglyStable_of_oneStepContraction` stated directly in terms
of `Integrable (fun z ↦ ‖F 0 z‖) (μ.map (Z 1))`. -/
theorem isStronglyStable_of_oneStepContraction_map
    (hZ : IsTwoSidedErgodicProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF0_map : Integrable (fun z : α ↦ ‖F 0 z‖) (μ.map (Z 1)))
    {K : α → ℝ} (hK_meas : Measurable K) (hK_nonneg : ∀ z : α, 0 ≤ K z)
    (hF_lip : ∀ x x' : E, ∀ z : α, ‖F x z - F x' z‖ ≤ K z * ‖x - x'‖)
    (hcon : (∫⁻ ω, ENNReal.ofReal (max (MeasureTheory.erealLog (K (Z 1 ω))).toReal 0) ∂μ) <
      ∫⁻ ω, (-MeasureTheory.erealLog (K (Z 1 ω))).toENNReal ∂μ) :
    IsStronglyStable F Z μ :=
  isStronglyStable_of_oneStepContraction hZ hF_meas
    ((integrable_map_measure ((hF_meas.comp (measurable_const.prodMk measurable_id)).norm
      ).aestronglyMeasurable (hZ.aemeasurable 1)).mp hF0_map) hK_meas hK_nonneg hF_lip hcon

/-- Positive-factor integrable-logarithm specialization of
`isStronglyStable_of_oneStepContraction`. -/
theorem isStronglyStable_of_oneStepContraction_log_lt_zero
    (hZ : IsTwoSidedErgodicProcess Z μ) (hF_meas : Measurable (Function.uncurry F))
    (hF0 : Integrable (fun ω ↦ ‖F 0 (Z 1 ω)‖) μ)
    {K : α → ℝ} (hK_meas : Measurable K) (hK_nonneg : ∀ z : α, 0 ≤ K z)
    (hF_lip : ∀ x x' : E, ∀ z : α, ‖F x z - F x' z‖ ≤ K z * ‖x - x'‖)
    (hK_pos : ∀ᵐ ω ∂μ, 0 < K (Z 1 ω))
    (hlog_int : Integrable (fun ω ↦ Real.log (K (Z 1 ω))) μ)
    (hlog_neg : ∫ ω, Real.log (K (Z 1 ω)) ∂μ < 0) :
    IsStronglyStable F Z μ := by
  refine isStronglyStable_of_oneStepContraction hZ hF_meas hF0 hK_meas hK_nonneg hF_lip ?_
  let gPos : Ω → ℝ := fun ω ↦ max (Real.log (K (Z 1 ω))) 0
  let gNeg : Ω → ℝ := fun ω ↦ max (-Real.log (K (Z 1 ω))) 0
  have hgPos_int : Integrable gPos μ := hlog_int.pos_part
  have hgNeg_int : Integrable gNeg μ := hlog_int.neg.pos_part
  have hsplit : (fun ω ↦ Real.log (K (Z 1 ω))) = fun ω ↦ gPos ω - gNeg ω :=
    funext fun _ ↦ (max_zero_sub_max_neg_zero_eq_self _).symm
  have hint_lt : ∫ ω, gPos ω ∂μ < ∫ ω, gNeg ω ∂μ := by
    rw [hsplit, integral_sub hgPos_int hgNeg_int] at hlog_neg; linarith
  have hgNeg_pos : 0 < ∫ ω, gNeg ω ∂μ :=
    (integral_nonneg fun _ ↦ le_max_right _ _).trans_lt hint_lt
  have hae_pos : (fun ω ↦ ENNReal.ofReal
      (max (MeasureTheory.erealLog (K (Z 1 ω))).toReal 0)) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (gPos ω) :=
    hK_pos.mono fun _ hpos ↦ by
      dsimp only [gPos]; rw [MeasureTheory.erealLog_of_pos hpos, EReal.toReal_coe]
  have hae_neg : (fun ω ↦ (-MeasureTheory.erealLog (K (Z 1 ω))).toENNReal) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (gNeg ω) :=
    hK_pos.mono fun _ hpos ↦ by
      dsimp only [gNeg]
      rw [MeasureTheory.erealLog_of_pos hpos, ← EReal.coe_neg, EReal.real_coe_toENNReal,
        ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (by positivity)]
  rw [lintegral_congr_ae hae_pos, lintegral_congr_ae hae_neg,
    ← ofReal_integral_eq_lintegral_ofReal hgPos_int
      (Eventually.of_forall fun _ ↦ le_max_right _ _),
    ← ofReal_integral_eq_lintegral_ofReal hgNeg_int
      (Eventually.of_forall fun _ ↦ le_max_right _ _)]
  exact (ENNReal.ofReal_lt_ofReal_iff hgNeg_pos).mpr hint_lt

end Prop1General

/-- Two-dimensional non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` driven by two-sided fair coin
flips, with random Lipschitz constants alternating between `1 / 4` and `3 / 2` (strictly expansive
with probability `1 / 2` while `∫ log K_{Z_1} < 0`). -/
theorem exists_prop1_contractive_witness :
    ∃ (μ : Measure (ℤ → Bool)) (Z : ℤ → (ℤ → Bool) → Bool)
      (F : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2)) (K : Bool → ℝ),
      IsProbabilityMeasure μ ∧ IsTwoSidedErgodicProcess Z μ ∧ Measurable (Function.uncurry F) ∧
      Integrable (fun ω ↦ ‖F 0 (Z 1 ω)‖) μ ∧ Measurable K ∧ (∀ b : Bool, 0 < K b) ∧
      (∃ b : Bool, 1 < K b) ∧
      (∀ x x' : EuclideanSpace ℝ (Fin 2), ∀ b : Bool, ‖F x b - F x' b‖ ≤ K b * ‖x - x'‖) ∧
      Integrable (fun ω ↦ Real.log (K (Z 1 ω))) μ ∧ ∫ ω, Real.log (K (Z 1 ω)) ∂μ < 0 ∧
      IsStronglyStable F Z μ := by
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
  let Z : ℤ → (ℤ → Bool) → Bool := fun i ω ↦ ω i
  let K : Bool → ℝ := fun b ↦ if b then (3 / 2 : ℝ) else (1 / 4 : ℝ)
  let kick : Bool → EuclideanSpace ℝ (Fin 2) :=
    fun b ↦ if b then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
  let F : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) := fun x b ↦ K b • x + kick b
  have hZ_erg : IsTwoSidedErgodicProcess Z μ := isTwoSidedErgodicProcess_coinFlip
  have hK_meas : Measurable K := measurable_of_countable _
  have hF_meas : Measurable (Function.uncurry F) :=
    ((hK_meas.comp measurable_snd).smul measurable_fst).add
      ((measurable_of_countable kick).comp measurable_snd)
  have hF0_int : Integrable (fun ω ↦ ‖F 0 (Z 1 ω)‖) μ := by
    refine Integrable.of_bound
      (((hF_meas.comp (measurable_const.prodMk (measurable_pi_apply 1))).norm).aestronglyMeasurable)
      1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    cases hb : ω 1
    · dsimp [F, Z, kick]; rw [hb, smul_zero, zero_add]; simp [PiLp.norm_single]
    · dsimp [F, Z, kick]; rw [hb, smul_zero, zero_add]; simp [PiLp.norm_single]
  have hK_pos : ∀ b : Bool, 0 < K b := fun b ↦ by cases b <;> norm_num [K]
  have hF_lip : ∀ x x' : EuclideanSpace ℝ (Fin 2), ∀ b : Bool,
      ‖F x b - F x' b‖ ≤ K b * ‖x - x'‖ := fun x x' b ↦ by
    dsimp [F]; rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (hK_pos b).le]
  have hmap1 : μ.map (Z 1) = uniformBoolMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℤ ↦ uniformBoolMeasure) 1
  have hlog_int : Integrable (fun ω ↦ Real.log (K (Z 1 ω))) μ := by
    refine Integrable.of_bound
      ((Real.measurable_log.comp (hK_meas.comp (measurable_pi_apply 1))).aestronglyMeasurable)
      (|Real.log (3 / 2)| + |Real.log (1 / 4)|) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    cases hb : ω 1
    · dsimp [K, Z]; rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
      linarith [abs_nonneg (Real.log (3 / 2))]
    · dsimp [K, Z]; rw [hb]; simp only [↓reduceIte]
      linarith [abs_nonneg (Real.log (1 / 4))]
  have hlog_neg : ∫ ω, Real.log (K (Z 1 ω)) ∂μ < 0 := by
    have heq : ∫ ω, Real.log (K (Z 1 ω)) ∂μ = ∫ b, Real.log (K b) ∂(μ.map (Z 1)) :=
      (integral_map (μ := μ) (φ := Z 1) (f := fun b ↦ Real.log (K b))
        (measurable_pi_apply (1 : ℤ)).aemeasurable
        (Real.measurable_log.comp hK_meas).aestronglyMeasurable).symm
    rw [heq, hmap1, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have hmb : ∀ b : Bool, uniformBoolMeasure.real {b} = (1 / 2 : ℝ) := fun b ↦ by
      rw [MeasureTheory.measureReal_uniformBoolMeasure_singleton b]; norm_num
    rw [hmb true, hmb false]; dsimp [K]
    rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
  exact ⟨μ, Z, F, K, inferInstance, hZ_erg, hF_meas, hF0_int, hK_meas, hK_pos,
    ⟨true, by norm_num [K]⟩, hF_lip, hlog_int, hlog_neg,
    isStronglyStable_of_oneStepContraction_log_lt_zero hZ_erg hF_meas hF0_int hK_meas
      (fun b ↦ (hK_pos b).le) hF_lip (Eventually.of_forall fun ω ↦ hK_pos (Z 1 ω)) hlog_int
      hlog_neg⟩

end Proposition1OneStepContraction

end Papers.arxiv_2304_04657
