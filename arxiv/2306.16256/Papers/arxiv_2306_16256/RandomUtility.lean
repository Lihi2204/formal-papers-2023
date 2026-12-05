module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joris van de Klundert, Roberto Cominetti,
   Yun Liu, Qingxia Kong, "The interdependence between hospital choice and waiting time -- with
   a case study in urban China", arXiv:2306.16256, https://arxiv.org/abs/2306.16256v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.DiscreteChoice.Surplus

/-!
# Random Utility Discrete Choice Setup, Smoothness, Recession, and Boundary Zeros

Formalizes the additive random utility foundations of
`choiceandwaiting.tex` (`arXiv:2306.16256`) on
`PaperLib.Probability.Decision.DiscreteChoice.Surplus`:

1. **Opt-out indexing and linear waiting-time utilities**: `optOutUtilityVec`,
   `waitUtilityWithOptOut`, and `waitUtilityNoOptOut`, with `Continuous`, `ConvexOn ℝ univ`,
   `HasFDerivAt`, `HasDerivAt`, `Differentiable`, and `ContDiff ℝ 1` in waiting times `w`.
2. **Smoothness and convexity of expected surplus**: `theorem_1_surplus_convex_smooth` under
   standard Lean axioms, plus specializations for absolutely continuous joint noise, pairwise
   independent atomless marginals, and zero-mean shocks.
3. **Affine-wait-time recession slopes**: `tendsto_recessionQuotient_surplus_waitWithOptOut`,
   `tendsto_recessionQuotient_surplus_waitNoOptOut`, and `TauCeti.recessionFun` equivalents.
4. **Zero choice probabilities under bounded noise**: `remark_zero_choiceProb_of_bounded_noise`
   and the `Fin 2` centered uniform non-vacuity witness `fin2_centeredUniform_witness`.

## Main declarations

* `Papers.arxiv_2306_16256.optOutUtilityVec`, `Papers.arxiv_2306_16256.waitUtilityWithOptOut`,
  `Papers.arxiv_2306_16256.waitUtilityNoOptOut`
* `Papers.arxiv_2306_16256.theorem_1_surplus_convex_smooth`,
  `Papers.arxiv_2306_16256.theorem_1_of_absolutelyContinuous`,
  `Papers.arxiv_2306_16256.theorem_1_of_pairwise_indepFun_noAtoms`,
  `Papers.arxiv_2306_16256.theorem_1_zero_mean`
* `Papers.arxiv_2306_16256.tendsto_recessionQuotient_surplus_waitWithOptOut`,
  `Papers.arxiv_2306_16256.tendsto_recessionQuotient_surplus_waitNoOptOut`
* `Papers.arxiv_2306_16256.remark_zero_choiceProb_of_bounded_noise`,
  `Papers.arxiv_2306_16256.fin2_centeredUniform_witness`
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16256

open Filter MeasureTheory ProbabilityTheory Set Topology

/-! ### 1. Opt-Out Utility Indexing and Affine Wait-Time Utilities -/

section OptOutAndWaitUtilities

/-- Utility vector on `Option I` placing `u₀` at `none` and `u i` at `some i`. -/
def optOutUtilityVec {I : Type*} (u₀ : ℝ) (u : I → ℝ) : Option I → ℝ := Option.elim' u₀ u

/-- Definitional expansion of `optOutUtilityVec`. -/
theorem optOutUtilityVec_def {I : Type*} (u₀ : ℝ) (u : I → ℝ) :
    optOutUtilityVec u₀ u = Option.elim' u₀ u := by rfl

/-- At `none`, `optOutUtilityVec u₀ u` evaluates to `u₀`. -/
@[simp]
theorem optOutUtilityVec_none {I : Type*} (u₀ : ℝ) (u : I → ℝ) :
    optOutUtilityVec u₀ u none = u₀ := by rfl

/-- At `some i`, `optOutUtilityVec u₀ u` evaluates to `u i`. -/
@[simp]
theorem optOutUtilityVec_some {I : Type*} (u₀ : ℝ) (u : I → ℝ) (i : I) :
    optOutUtilityVec u₀ u (some i) = u i := by rfl

/-- Pointwise evaluation of `optOutUtilityVec`. -/
theorem optOutUtilityVec_apply {I : Type*} (u₀ : ℝ) (u : I → ℝ) (j : Option I) :
    optOutUtilityVec u₀ u j = Option.elim' u₀ u j := by rfl

/-- Linear-in-waiting-time deterministic utility on `Option I` with opt-out utility `uBar₀`. -/
def waitUtilityWithOptOut {I : Type*} (uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) :
    Option I → ℝ := Option.elim' uBar₀ (fun i ↦ uBar i - α * w i)

/-- Definitional expansion of `waitUtilityWithOptOut`. -/
theorem waitUtilityWithOptOut_def {I : Type*} (uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) :
    waitUtilityWithOptOut uBar₀ uBar α w = Option.elim' uBar₀ (fun i ↦ uBar i - α * w i) := by
  rfl

/-- At `none`, `waitUtilityWithOptOut` evaluates to `uBar₀`. -/
@[simp]
theorem waitUtilityWithOptOut_none {I : Type*} (uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ)
    (w : I → ℝ) : waitUtilityWithOptOut uBar₀ uBar α w none = uBar₀ := by rfl

/-- At `some i`, `waitUtilityWithOptOut` evaluates to `uBar i - α * w i`. -/
@[simp]
theorem waitUtilityWithOptOut_some {I : Type*} (uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ)
    (w : I → ℝ) (i : I) : waitUtilityWithOptOut uBar₀ uBar α w (some i) = uBar i - α * w i := by
  rfl

/-- Linear-in-waiting-time deterministic utility on `I` without an opt-out alternative. -/
def waitUtilityNoOptOut {I : Type*} (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) (i : I) : ℝ :=
  uBar i - α * w i

/-- Definitional expansion of `waitUtilityNoOptOut`. -/
theorem waitUtilityNoOptOut_def {I : Type*} (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) :
    waitUtilityNoOptOut uBar α w = fun i ↦ uBar i - α * w i := by rfl

/-- Pointwise evaluation of `waitUtilityNoOptOut`. -/
@[simp]
theorem waitUtilityNoOptOut_apply {I : Type*} (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) (i : I) :
    waitUtilityNoOptOut uBar α w i = uBar i - α * w i := by rfl

private def waitOptOutShiftCLM (I : Type*) (α : ℝ) : (I → ℝ) →L[ℝ] (Option I → ℝ) where
  toLinearMap :=
    { toFun := fun h ↦ optOutUtilityVec 0 (fun i ↦ -(α * h i))
      map_add' := fun h₁ h₂ ↦ by ext j; cases j <;> simp [Pi.add_apply]; ring
      map_smul' := fun c h ↦ by ext j; cases j <;> simp [smul_eq_mul]; ring }
  cont := continuous_pi fun j ↦ match j with
    | none => by simp only [optOutUtilityVec_none]; exact continuous_const
    | some i => by simp only [optOutUtilityVec_some]; fun_prop

private def waitNoOptOutShiftCLM (I : Type*) (α : ℝ) : (I → ℝ) →L[ℝ] (I → ℝ) where
  toLinearMap :=
    { toFun := fun h i ↦ -(α * h i)
      map_add' := fun h₁ h₂ ↦ by ext i; simp only [Pi.add_apply]; ring
      map_smul' := fun c h ↦ by ext i; simp [smul_eq_mul]; ring }
  cont := continuous_pi fun i ↦ by fun_prop

private lemma waitUtilityWithOptOut_eq_const_add_clm {I : Type*} (uBar₀ : ℝ) (uBar : I → ℝ)
    (α : ℝ) :
    waitUtilityWithOptOut uBar₀ uBar α =
      fun w ↦ optOutUtilityVec uBar₀ uBar + waitOptOutShiftCLM I α w := by
  ext w j; cases j <;> simp [waitOptOutShiftCLM, sub_eq_add_neg]

private lemma waitUtilityNoOptOut_eq_const_add_clm {I : Type*} (uBar : I → ℝ) (α : ℝ) :
    waitUtilityNoOptOut uBar α = fun w ↦ uBar + waitNoOptOutShiftCLM I α w := by
  ext w i; simp [waitNoOptOutShiftCLM, sub_eq_add_neg]

private lemma const_add_clm_affine {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (u₀ : F) (L : E →L[ℝ] F) {w₁ w₂ : E} {a b : ℝ} (hab : a + b = 1) :
    u₀ + L (a • w₁ + b • w₂) = a • (u₀ + L w₁) + b • (u₀ + L w₂) := by
  rw [map_add, map_smul, map_smul, smul_add, smul_add]
  have hu : u₀ = a • u₀ + b • u₀ := by rw [← add_smul, hab, one_smul]
  conv_lhs => rw [hu]
  abel

private lemma convexOn_univ_surplusFun_const_add_clm {ι Ω E : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {ε : ι → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] (hε : ∀ j, Integrable (ε j) P)
    (u₀ : ι → ℝ) (L : E →L[ℝ] (ι → ℝ)) :
    ConvexOn ℝ Set.univ (fun w : E ↦ surplusFun ε P (u₀ + L w)) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [const_add_clm_affine u₀ L hab]
  exact (convexOn_univ_surplusFun hε).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma hasDerivAt_update_of_hasFDerivAt {I : Type*} [Fintype I] [DecidableEq I]
    {f : (I → ℝ) → ℝ} {c : I → ℝ} {w : I → ℝ} (i : I)
    (hf : HasFDerivAt f
      (∑ j : I, c j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) j) w) :
    HasDerivAt (fun t : ℝ ↦ f (Function.update w i (w i + t))) (c i) 0 := by
  have hfun : (fun t : ℝ ↦ f (Function.update w i (w i + t))) =
      fun t : ℝ ↦ f (w + t • Pi.single i (1 : ℝ)) := by
    ext t; congr 1; ext j
    by_cases hji : j = i <;> simp [hji, Function.update_of_ne, Pi.single_eq_of_ne]
  rw [hfun]
  have hline : HasDerivAt (fun t : ℝ ↦ w + t • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add w
  have hf0 : HasFDerivAt f
      (∑ j : I, c j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) j)
      (w + (0 : ℝ) • Pi.single i (1 : ℝ)) := by simpa only [zero_smul, add_zero] using hf
  have hval : (∑ j : I, c j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) j)
      (Pi.single i (1 : ℝ)) = c i := by
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  simpa [Function.comp_def, hval] using hf0.comp_hasDerivAt 0 hline

private lemma update_eq_add_mul_single {I : Type*} [DecidableEq I] (w : I → ℝ) (i : I) (t : ℝ) :
    w + t • Pi.single i (1 : ℝ) = Function.update w i (w i + t) := by
  ext j; by_cases hji : j = i <;> simp [hji, Function.update_of_ne, Pi.single_eq_of_ne]

/-- Affine decomposition of `waitUtilityWithOptOut` along `w₀ + t • d`. -/
theorem waitUtilityWithOptOut_add_smul {I : Type*} (uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ)
    (w₀ : I → ℝ) (t : ℝ) (d : I → ℝ) :
    waitUtilityWithOptOut uBar₀ uBar α (w₀ + t • d) =
      waitUtilityWithOptOut uBar₀ uBar α w₀ + t • optOutUtilityVec 0 (fun i ↦ -(α * d i)) := by
  ext j; cases j <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Affine combination identity for `waitUtilityWithOptOut`. -/
theorem waitUtilityWithOptOut_affine {I : Type*} (uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ)
    {w₁ w₂ : I → ℝ} {a b : ℝ} (hab : a + b = 1) :
    waitUtilityWithOptOut uBar₀ uBar α (a • w₁ + b • w₂) =
      a • waitUtilityWithOptOut uBar₀ uBar α w₁ + b • waitUtilityWithOptOut uBar₀ uBar α w₂ := by
  simp only [waitUtilityWithOptOut_eq_const_add_clm]
  exact const_add_clm_affine (optOutUtilityVec uBar₀ uBar) (waitOptOutShiftCLM I α) hab

/-- Affine decomposition of `waitUtilityNoOptOut` along `w₀ + t • d`. -/
theorem waitUtilityNoOptOut_add_smul {I : Type*} (uBar : I → ℝ) (α : ℝ) (w₀ : I → ℝ)
    (t : ℝ) (d : I → ℝ) :
    waitUtilityNoOptOut uBar α (w₀ + t • d) =
      waitUtilityNoOptOut uBar α w₀ + t • (fun i ↦ -(α * d i)) := by
  ext i; simp only [waitUtilityNoOptOut_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Affine combination identity for `waitUtilityNoOptOut`. -/
theorem waitUtilityNoOptOut_affine {I : Type*} (uBar : I → ℝ) (α : ℝ)
    {w₁ w₂ : I → ℝ} {a b : ℝ} (hab : a + b = 1) :
    waitUtilityNoOptOut uBar α (a • w₁ + b • w₂) =
      a • waitUtilityNoOptOut uBar α w₁ + b • waitUtilityNoOptOut uBar α w₂ := by
  simp only [waitUtilityNoOptOut_eq_const_add_clm]
  exact const_add_clm_affine uBar (waitNoOptOutShiftCLM I α) hab

/-- Continuity of the opt-out affine waiting-time utility map. -/
theorem continuous_waitUtilityWithOptOut {I : Type*} (uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ) :
    Continuous (waitUtilityWithOptOut uBar₀ uBar α) := by
  rw [waitUtilityWithOptOut_eq_const_add_clm]
  exact continuous_const.add (waitOptOutShiftCLM I α).continuous

/-- Continuity of the no-opt-out affine waiting-time utility map. -/
theorem continuous_waitUtilityNoOptOut {I : Type*} (uBar : I → ℝ) (α : ℝ) :
    Continuous (waitUtilityNoOptOut uBar α) := by
  rw [waitUtilityNoOptOut_eq_const_add_clm]
  exact continuous_const.add (waitNoOptOutShiftCLM I α).continuous

/-- Continuity of expected surplus in waiting times (with opt-out). -/
theorem continuous_surplusFun_waitWithOptOut {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {ε : Option I → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ) :
    Continuous (fun w : I → ℝ ↦ surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α w)) :=
  (lipschitzWith_surplusFun hε).continuous.comp (continuous_waitUtilityWithOptOut uBar₀ uBar α)

/-- Global convexity of expected surplus in waiting times (with opt-out). -/
theorem convexOn_univ_surplusFun_waitWithOptOut {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {ε : Option I → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ) :
    ConvexOn ℝ Set.univ
      (fun w : I → ℝ ↦ surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α w)) := by
  simp only [waitUtilityWithOptOut_eq_const_add_clm]
  exact convexOn_univ_surplusFun_const_add_clm hε (optOutUtilityVec uBar₀ uBar)
    (waitOptOutShiftCLM I α)

/-- Fréchet derivative of expected surplus in waiting times (with opt-out). -/
theorem hasFDerivAt_surplusFun_waitWithOptOut {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {ε : Option I → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P)
    (uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) :
    HasFDerivAt (fun w' : I → ℝ ↦ surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α w'))
      (∑ i : I, (-α * choiceProb ε P (waitUtilityWithOptOut uBar₀ uBar α w) (some i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i) w := by
  have hmap : HasFDerivAt (waitUtilityWithOptOut uBar₀ uBar α) (waitOptOutShiftCLM I α) w := by
    rw [waitUtilityWithOptOut_eq_const_add_clm]
    simpa using (hasFDerivAt_const (optOutUtilityVec uBar₀ uBar) w).add
      (waitOptOutShiftCLM I α).hasFDerivAt
  have hcomp :=
    (hasFDerivAt_surplusFun hε htie (waitUtilityWithOptOut uBar₀ uBar α w)).comp w hmap
  have hclm :
      (∑ j : Option I, choiceProb ε P (waitUtilityWithOptOut uBar₀ uBar α w) j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option I ↦ ℝ) j).comp
          (waitOptOutShiftCLM I α) =
        ∑ i : I, (-α * choiceProb ε P (waitUtilityWithOptOut uBar₀ uBar α w) (some i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i := by
    ext h
    simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Fintype.sum_option]
    have hnone : waitOptOutShiftCLM I α h none = 0 := rfl
    rw [hnone, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsome : waitOptOutShiftCLM I α h (some i) = -(α * h i) := rfl
    rw [hsome]; ring
  rwa [hclm] at hcomp

/-- Coordinate partial derivative of expected surplus along `Function.update` (with opt-out). -/
theorem hasDerivAt_surplusFun_waitWithOptOut_update {I Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ω] {ε : Option I → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P)
    (uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) (i : I) :
    HasDerivAt (fun t : ℝ ↦
        surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α (Function.update w i (w i + t))))
      (-α * choiceProb ε P (waitUtilityWithOptOut uBar₀ uBar α w) (some i)) 0 :=
  hasDerivAt_update_of_hasFDerivAt i
    (hasFDerivAt_surplusFun_waitWithOptOut hε htie uBar₀ uBar α w)

/-- Coordinate partial derivative of expected surplus along `w + t • Pi.single i 1`
(with opt-out). -/
theorem hasDerivAt_surplusFun_waitWithOptOut_add_mul_single {I Ω : Type*} [Fintype I]
    [DecidableEq I] [MeasurableSpace Ω] {ε : Option I → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P)
    (uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) (i : I) :
    HasDerivAt
      (fun t : ℝ ↦ surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α (w + t • Pi.single i 1)))
      (-α * choiceProb ε P (waitUtilityWithOptOut uBar₀ uBar α w) (some i)) 0 := by
  simpa only [update_eq_add_mul_single] using
    hasDerivAt_surplusFun_waitWithOptOut_update hε htie uBar₀ uBar α w i

/-- Global differentiability of expected surplus in waiting times (with opt-out). -/
theorem differentiable_surplusFun_waitWithOptOut {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {ε : Option I → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P)
    (uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ) :
    Differentiable ℝ (fun w : I → ℝ ↦ surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α w)) :=
  fun w ↦ (hasFDerivAt_surplusFun_waitWithOptOut hε htie uBar₀ uBar α w).differentiableAt

/-- Continuous differentiability (`ContDiff ℝ 1`) of expected surplus in waiting times
(with opt-out). -/
theorem contDiff_one_surplusFun_waitWithOptOut {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {ε : Option I → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P)
    (uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ) :
    ContDiff ℝ 1 (fun w : I → ℝ ↦ surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α w)) := by
  rw [waitUtilityWithOptOut_eq_const_add_clm]
  exact (contDiff_one_surplusFun hε htie).comp
    ((contDiff_const.add (waitOptOutShiftCLM I α).contDiff).of_le le_top)

/-- Continuity of expected surplus in waiting times (without opt-out). -/
theorem continuous_surplusFun_waitNoOptOut {I Ω : Type*} [Fintype I] [Nonempty I]
    [MeasurableSpace Ω] {ε : I → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (uBar : I → ℝ) (α : ℝ) :
    Continuous (fun w : I → ℝ ↦ surplusFun ε P (waitUtilityNoOptOut uBar α w)) :=
  (lipschitzWith_surplusFun hε).continuous.comp (continuous_waitUtilityNoOptOut uBar α)

/-- Global convexity of expected surplus in waiting times (without opt-out). -/
theorem convexOn_univ_surplusFun_waitNoOptOut {I Ω : Type*} [Fintype I] [Nonempty I]
    [MeasurableSpace Ω] {ε : I → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (uBar : I → ℝ) (α : ℝ) :
    ConvexOn ℝ Set.univ (fun w : I → ℝ ↦ surplusFun ε P (waitUtilityNoOptOut uBar α w)) := by
  simp only [waitUtilityNoOptOut_eq_const_add_clm]
  exact convexOn_univ_surplusFun_const_add_clm hε uBar (waitNoOptOutShiftCLM I α)

/-- Fréchet derivative of expected surplus in waiting times (without opt-out). -/
theorem hasFDerivAt_surplusFun_waitNoOptOut {I Ω : Type*} [Fintype I] [Nonempty I]
    [MeasurableSpace Ω] {ε : I → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P)
    (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) :
    HasFDerivAt (fun w' : I → ℝ ↦ surplusFun ε P (waitUtilityNoOptOut uBar α w'))
      (∑ i : I, (-α * choiceProb ε P (waitUtilityNoOptOut uBar α w) i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i) w := by
  have hmap : HasFDerivAt (waitUtilityNoOptOut uBar α) (waitNoOptOutShiftCLM I α) w := by
    rw [waitUtilityNoOptOut_eq_const_add_clm]
    simpa using (hasFDerivAt_const uBar w).add (waitNoOptOutShiftCLM I α).hasFDerivAt
  have hcomp := (hasFDerivAt_surplusFun hε htie (waitUtilityNoOptOut uBar α w)).comp w hmap
  have hclm :
      (∑ j : I, choiceProb ε P (waitUtilityNoOptOut uBar α w) j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) j).comp
          (waitNoOptOutShiftCLM I α) =
        ∑ i : I, (-α * choiceProb ε P (waitUtilityNoOptOut uBar α w) i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i := by
    ext h
    simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : waitNoOptOutShiftCLM I α h i = -(α * h i) := rfl
    rw [hi]; ring
  rwa [hclm] at hcomp

/-- Coordinate partial derivative of expected surplus along `Function.update`
(without opt-out). -/
theorem hasDerivAt_surplusFun_waitNoOptOut_update {I Ω : Type*} [Fintype I] [Nonempty I]
    [DecidableEq I] [MeasurableSpace Ω] {ε : I → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P)
    (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) (i : I) :
    HasDerivAt
      (fun t : ℝ ↦ surplusFun ε P (waitUtilityNoOptOut uBar α (Function.update w i (w i + t))))
      (-α * choiceProb ε P (waitUtilityNoOptOut uBar α w) i) 0 :=
  hasDerivAt_update_of_hasFDerivAt i (hasFDerivAt_surplusFun_waitNoOptOut hε htie uBar α w)

/-- Coordinate partial derivative of expected surplus along `w + t • Pi.single i 1`
(without opt-out). -/
theorem hasDerivAt_surplusFun_waitNoOptOut_add_mul_single {I Ω : Type*} [Fintype I] [Nonempty I]
    [DecidableEq I] [MeasurableSpace Ω] {ε : I → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P)
    (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) (i : I) :
    HasDerivAt
      (fun t : ℝ ↦ surplusFun ε P (waitUtilityNoOptOut uBar α (w + t • Pi.single i 1)))
      (-α * choiceProb ε P (waitUtilityNoOptOut uBar α w) i) 0 := by
  simpa only [update_eq_add_mul_single] using
    hasDerivAt_surplusFun_waitNoOptOut_update hε htie uBar α w i

/-- Global differentiability of expected surplus in waiting times (without opt-out). -/
theorem differentiable_surplusFun_waitNoOptOut {I Ω : Type*} [Fintype I] [Nonempty I]
    [MeasurableSpace Ω] {ε : I → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P) (uBar : I → ℝ) (α : ℝ) :
    Differentiable ℝ (fun w : I → ℝ ↦ surplusFun ε P (waitUtilityNoOptOut uBar α w)) :=
  fun w ↦ (hasFDerivAt_surplusFun_waitNoOptOut hε htie uBar α w).differentiableAt

/-- Continuous differentiability (`ContDiff ℝ 1`) of expected surplus in waiting times
(without opt-out). -/
theorem contDiff_one_surplusFun_waitNoOptOut {I Ω : Type*} [Fintype I] [Nonempty I]
    [MeasurableSpace Ω] {ε : I → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P) (uBar : I → ℝ) (α : ℝ) :
    ContDiff ℝ 1 (fun w : I → ℝ ↦ surplusFun ε P (waitUtilityNoOptOut uBar α w)) := by
  rw [waitUtilityNoOptOut_eq_const_add_clm]
  exact (contDiff_one_surplusFun hε htie).comp
    ((contDiff_const.add (waitNoOptOutShiftCLM I α).contDiff).of_le le_top)

end OptOutAndWaitUtilities

/-! ### 2. Smoothness, Convexity, and Choice-Probability Derivatives of Expected Surplus -/

section Theorem1

/-- Expected surplus is globally convex and `C¹`, weak and strict choice probabilities coincide
and sum to `1`, and the Fréchet and coordinate derivatives equal the choice probabilities. -/
theorem theorem_1_surplus_convex_smooth {ι Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace Ω] {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (htie : IsTieFree ε P) :
    ConvexOn ℝ Set.univ (surplusFun ε P) ∧ ContDiff ℝ 1 (surplusFun ε P) ∧
      (∀ u i, choiceProb ε P u i = strictChoiceProb ε P u i) ∧
      (∀ u, ∑ i : ι, choiceProb ε P u i = 1) ∧
      (∀ u, HasFDerivAt (surplusFun ε P) (∑ j : ι, choiceProb ε P u j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) u) ∧
      (∀ u i, HasDerivAt
        (fun t : ℝ ↦ surplusFun ε P (Function.update u i (u i + t))) (choiceProb ε P u i) 0) ∧
      (∀ u i, HasDerivAt
        (fun t : ℝ ↦ surplusFun ε P (u + t • Pi.single i 1)) (choiceProb ε P u i) 0) :=
  ⟨convexOn_univ_surplusFun hε, contDiff_one_surplusFun hε htie,
    fun u i ↦ choiceProb_eq_strictChoiceProb htie u i,
    fun u ↦ sum_choiceProb (fun j ↦ (hε j).aemeasurable) htie u,
    fun u ↦ hasFDerivAt_surplusFun hε htie u,
    fun u i ↦ hasDerivAt_update_of_hasFDerivAt i (hasFDerivAt_surplusFun hε htie u),
    fun u i ↦ hasDerivAt_surplusFun_add_mul_single hε htie u i⟩

/-- Specialization of expected-surplus convexity and `C¹` differentiability to noise vectors with
joint law absolutely continuous with respect to Lebesgue measure. -/
theorem theorem_1_of_absolutelyContinuous {ι Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace Ω] {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (hac : P.map (fun ω j ↦ ε j ω) ≪ volume) :
    ConvexOn ℝ Set.univ (surplusFun ε P) ∧ ContDiff ℝ 1 (surplusFun ε P) ∧
      (∀ u i, choiceProb ε P u i = strictChoiceProb ε P u i) ∧
      (∀ u, ∑ i : ι, choiceProb ε P u i = 1) ∧
      (∀ u, HasFDerivAt (surplusFun ε P) (∑ j : ι, choiceProb ε P u j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) u) ∧
      (∀ u i, HasDerivAt
        (fun t : ℝ ↦ surplusFun ε P (Function.update u i (u i + t))) (choiceProb ε P u i) 0) ∧
      (∀ u i, HasDerivAt
        (fun t : ℝ ↦ surplusFun ε P (u + t • Pi.single i 1)) (choiceProb ε P u i) 0) :=
  theorem_1_surplus_convex_smooth hε
    (IsTieFree.of_absolutelyContinuous (AEMeasurable.of_eval fun j ↦ (hε j).aemeasurable) hac)

/-- Specialization of expected-surplus convexity and `C¹` differentiability to pairwise
independent noise components with atomless marginal laws. -/
theorem theorem_1_of_pairwise_indepFun_noAtoms {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [MeasurableSpace Ω] {ε : ι → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hε : ∀ j, Integrable (ε j) P)
    (hindep : Pairwise fun i j ↦ IndepFun (ε i) (ε j) P)
    (hno : ∀ j, NullSingletonClass (P.map (ε j))) :
    ConvexOn ℝ Set.univ (surplusFun ε P) ∧ ContDiff ℝ 1 (surplusFun ε P) ∧
      (∀ u i, choiceProb ε P u i = strictChoiceProb ε P u i) ∧
      (∀ u, ∑ i : ι, choiceProb ε P u i = 1) ∧
      (∀ u, HasFDerivAt (surplusFun ε P) (∑ j : ι, choiceProb ε P u j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) u) ∧
      (∀ u i, HasDerivAt
        (fun t : ℝ ↦ surplusFun ε P (Function.update u i (u i + t))) (choiceProb ε P u i) 0) ∧
      (∀ u i, HasDerivAt
        (fun t : ℝ ↦ surplusFun ε P (u + t • Pi.single i 1)) (choiceProb ε P u i) 0) :=
  theorem_1_surplus_convex_smooth hε
    (IsTieFree.of_pairwise_indepFun_noAtoms (fun j ↦ (hε j).aemeasurable) hindep hno)

/-- Under zero-mean random utility shocks, expected surplus dominates the deterministic maximum
utility. -/
theorem sup'_le_surplusFun_of_integral_eq_zero {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (hmean : ∀ j, ∫ ω, ε j ω ∂P = 0) (u : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty u ≤ surplusFun ε P u := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
  have hint := integral_mono (integrable_const_add_iff.2 (hε j)) (integrable_sup'_add hε u)
    fun ω ↦ Finset.le_sup' (fun k ↦ u k + ε k ω) (Finset.mem_univ j)
  rw [integral_add (integrable_const _) (hε j), integral_const, probReal_univ, one_smul,
    hmean j, add_zero] at hint
  simpa only [surplusFun_def] using hint

/-- Zero-mean variant of expected-surplus convexity, `C¹` regularity, choice-probability gradient,
and deterministic-maximum lower bound. -/
theorem theorem_1_zero_mean {ι Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace Ω] {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (hmean : ∀ j, ∫ ω, ε j ω ∂P = 0) (htie : IsTieFree ε P) :
    ConvexOn ℝ Set.univ (surplusFun ε P) ∧ ContDiff ℝ 1 (surplusFun ε P) ∧
      (∀ u i, choiceProb ε P u i = strictChoiceProb ε P u i) ∧
      (∀ u, ∑ i : ι, choiceProb ε P u i = 1) ∧
      (∀ u, HasFDerivAt (surplusFun ε P) (∑ j : ι, choiceProb ε P u j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) u) ∧
      (∀ u i, HasDerivAt
        (fun t : ℝ ↦ surplusFun ε P (Function.update u i (u i + t))) (choiceProb ε P u i) 0) ∧
      (∀ u, Finset.univ.sup' Finset.univ_nonempty u ≤ surplusFun ε P u) := by
  obtain ⟨hconv, hc1, heq, hsum, hfd, hupd, _⟩ := theorem_1_surplus_convex_smooth hε htie
  exact ⟨hconv, hc1, heq, hsum, hfd, hupd, sup'_le_surplusFun_of_integral_eq_zero hε hmean⟩

end Theorem1

/-! ### 3. Affine-Wait-Time Recession Slopes -/

section RecessionSlopes

private lemma sup'_smul_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    Finset.univ.sup' Finset.univ_nonempty (t • v) =
      t * Finset.univ.sup' Finset.univ_nonempty v := by
  refine le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' v hj) ht) ?_
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  rw [hmax]
  exact Finset.le_sup' (t • v) hj₀

private lemma sup'_option_elim'_mul {I : Type*} [Fintype I] {α : ℝ} (hα : 0 ≤ α) (f : I → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (Option.elim' (0 : ℝ) (fun i ↦ -(α * f i))) =
      α * Finset.univ.sup' Finset.univ_nonempty (Option.elim' (0 : ℝ) (-f)) := by
  have heq : Option.elim' (0 : ℝ) (fun i ↦ -(α * f i)) = α • Option.elim' (0 : ℝ) (-f) := by
    ext j; cases j <;> simp [smul_eq_mul]
  rw [heq, sup'_smul_of_nonneg _ hα]

/-- Simplifies the opt-out recession maximum `sup' (Option.elim' 0 (-d))` to `-min 0 (inf' d)`. -/
theorem sup'_option_elim'_neg_eq {I : Type*} [Fintype I] [Nonempty I] (d : I → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (Option.elim' (0 : ℝ) (-d)) =
      -min 0 (Finset.univ.inf' Finset.univ_nonempty d) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    cases j with
    | none =>
        simp only [Option.elim'_none]
        exact le_neg.2 (by simpa only [neg_zero] using min_le_left (0 : ℝ) _)
    | some i => exact neg_le_neg (min_le_of_right_le (Finset.inf'_le d (Finset.mem_univ i)))
  · rw [neg_le, le_min_iff]
    refine ⟨neg_nonpos.2 ?_, Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ neg_le.2 ?_⟩
    · exact Finset.le_sup' (Option.elim' (0 : ℝ) (-d)) (Finset.mem_univ none)
    · exact Finset.le_sup' (Option.elim' (0 : ℝ) (-d)) (Finset.mem_univ (some i))

/-- Simplifies `sup' (fun i ↦ -α * d i)` to `-α * inf' d` for `α ≥ 0`. -/
theorem sup'_neg_mul_eq_neg_mul_inf' {I : Type*} [Fintype I] [Nonempty I] {α : ℝ} (hα : 0 ≤ α)
    (d : I → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -α * d i) =
      -α * Finset.univ.inf' Finset.univ_nonempty d := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hi := Finset.inf'_le d (Finset.mem_univ i)
    calc -α * d i = -(α * d i) := by ring
      _ ≤ -(α * Finset.univ.inf' Finset.univ_nonempty d) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hi hα)
      _ = -α * Finset.univ.inf' Finset.univ_nonempty d := by ring
  · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
    rw [hmin]
    exact Finset.le_sup' (fun i ↦ -α * d i) hi₀

private lemma recessionFun_surplusFun_const_add_clm {ι Ω E : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {ε : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hε : ∀ j, Integrable (ε j) P)
    (u₀ : ι → ℝ) (L : E →L[ℝ] (ι → ℝ)) (d : E) :
    TauCeti.recessionFun (fun w : E ↦ (surplusFun ε P (u₀ + L w) : EReal)) d =
      ((Finset.univ.sup' Finset.univ_nonempty (L d) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.recessionFun_le_iff]
    intro w _ _ t ht
    rw [EReal.toReal_coe, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have hsmul : Finset.univ.sup' Finset.univ_nonempty (t • L d) =
        t * Finset.univ.sup' Finset.univ_nonempty (L d) := sup'_smul_of_nonneg _ ht.le
    have hsup := hsmul ▸ surplusFun_le_add_sup' hε (u₀ + L w) (t • L d)
    rw [add_assoc, ← map_smul, ← map_add] at hsup
    have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hsup) (inv_pos.2 ht).le
    simpa only [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] using hmul
  · have hle_ev : ∀ᶠ t : ℝ in atTop,
        ((t⁻¹ * (surplusFun ε P (u₀ + L (0 + t • d)) - surplusFun ε P (u₀ + L 0)) : ℝ) :
            EReal) ≤
          TauCeti.recessionFun (fun w : E ↦ (surplusFun ε P (u₀ + L w) : EReal)) d := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hmem := TauCeti.mul_sub_toReal_le_recessionFun
        (f := fun w : E ↦ (surplusFun ε P (u₀ + L w) : EReal)) (x := 0) (d := d)
        (EReal.coe_ne_top _) (EReal.coe_ne_bot _) ht
      simpa only [EReal.toReal_coe, ← EReal.coe_sub, ← EReal.coe_mul] using hmem
    have hlim : Tendsto (fun t : ℝ ↦
        t⁻¹ * (surplusFun ε P (u₀ + L (0 + t • d)) - surplusFun ε P (u₀ + L 0)))
        atTop (𝓝 (Finset.univ.sup' Finset.univ_nonempty (L d))) := by
      have hfun : (fun t : ℝ ↦
          t⁻¹ * (surplusFun ε P (u₀ + L (0 + t • d)) - surplusFun ε P (u₀ + L 0))) =
          fun t : ℝ ↦ t⁻¹ * (surplusFun ε P ((u₀ + L 0) + t • L d) - surplusFun ε P (u₀ + L 0)) :=
        funext fun t ↦ by rw [map_add, map_smul, add_assoc]
      rw [hfun]
      exact tendsto_recessionQuotient_surplusFun hε (u₀ + L 0) (L d)
    exact le_of_tendsto (continuous_coe_real_ereal.continuousAt.tendsto.comp hlim) hle_ev

/-- Asymptotic recession slope of `w ↦ surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α w)`
along direction `d`. -/
theorem tendsto_recessionQuotient_surplus_waitWithOptOut {I Ω : Type*} [Fintype I]
    [MeasurableSpace Ω] {ε : Option I → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (uBar₀ : ℝ) (uBar : I → ℝ) {α : ℝ} (hα : 0 < α)
    (w₀ d : I → ℝ) :
    Tendsto (fun t : ℝ ↦
        t⁻¹ * (surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α (w₀ + t • d)) -
          surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α w₀)))
      atTop (𝓝 (α * Finset.univ.sup' Finset.univ_nonempty (Option.elim' (0 : ℝ) (-d)))) := by
  have hfun : (fun t : ℝ ↦
      t⁻¹ * (surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α (w₀ + t • d)) -
        surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α w₀))) =
      fun t : ℝ ↦
        t⁻¹ * (surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α w₀ +
            t • optOutUtilityVec 0 (fun i ↦ -(α * d i))) -
          surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α w₀)) :=
    funext fun t ↦ by rw [waitUtilityWithOptOut_add_smul]
  rw [hfun, ← sup'_option_elim'_mul hα.le d]
  exact tendsto_recessionQuotient_surplusFun hε
    (waitUtilityWithOptOut uBar₀ uBar α w₀) (optOutUtilityVec 0 (fun i ↦ -(α * d i)))

/-- Explicit `-α * min 0 (inf' d)` form of the opt-out waiting-time recession limit when `I` is
nonempty. -/
theorem tendsto_recessionQuotient_surplus_waitWithOptOut_eq_neg_mul_min {I Ω : Type*} [Fintype I]
    [Nonempty I] [MeasurableSpace Ω] {ε : Option I → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hε : ∀ j, Integrable (ε j) P) (uBar₀ : ℝ) (uBar : I → ℝ)
    {α : ℝ} (hα : 0 < α) (w₀ d : I → ℝ) :
    Tendsto (fun t : ℝ ↦
        t⁻¹ * (surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α (w₀ + t • d)) -
          surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α w₀)))
      atTop (𝓝 (-α * min 0 (Finset.univ.inf' Finset.univ_nonempty d))) := by
  have heq : α * Finset.univ.sup' Finset.univ_nonempty (Option.elim' (0 : ℝ) (-d)) =
      -α * min 0 (Finset.univ.inf' Finset.univ_nonempty d) := by
    rw [sup'_option_elim'_neg_eq]; ring
  rw [← heq]
  exact tendsto_recessionQuotient_surplus_waitWithOptOut hε uBar₀ uBar hα w₀ d

/-- Extended-real `TauCeti.recessionFun` of `w ↦ surplusFun ε P (waitUtilityWithOptOut ... w)`. -/
theorem recessionFun_surplus_waitWithOptOut {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {ε : Option I → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (uBar₀ : ℝ) (uBar : I → ℝ) {α : ℝ} (hα : 0 < α)
    (d : I → ℝ) :
    TauCeti.recessionFun
        (fun w : I → ℝ ↦ (surplusFun ε P (waitUtilityWithOptOut uBar₀ uBar α w) : EReal)) d =
      ((α * Finset.univ.sup' Finset.univ_nonempty (Option.elim' (0 : ℝ) (-d)) : ℝ) : EReal) := by
  simp only [waitUtilityWithOptOut_eq_const_add_clm]
  rw [recessionFun_surplusFun_const_add_clm hε _ (waitOptOutShiftCLM I α) d]
  have heq : waitOptOutShiftCLM I α d = Option.elim' (0 : ℝ) (fun i ↦ -(α * d i)) := rfl
  rw [heq, sup'_option_elim'_mul hα.le d]

/-- Asymptotic recession slope of `w ↦ surplusFun ε P (waitUtilityNoOptOut uBar α w)` along
direction `d`. -/
theorem tendsto_recessionQuotient_surplus_waitNoOptOut {I Ω : Type*} [Fintype I] [Nonempty I]
    [MeasurableSpace Ω] {ε : I → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (uBar : I → ℝ) (α : ℝ) (w₀ d : I → ℝ) :
    Tendsto (fun t : ℝ ↦
        t⁻¹ * (surplusFun ε P (waitUtilityNoOptOut uBar α (w₀ + t • d)) -
          surplusFun ε P (waitUtilityNoOptOut uBar α w₀)))
      atTop (𝓝 (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -α * d i))) := by
  have hfun : (fun t : ℝ ↦
      t⁻¹ * (surplusFun ε P (waitUtilityNoOptOut uBar α (w₀ + t • d)) -
        surplusFun ε P (waitUtilityNoOptOut uBar α w₀))) =
      fun t : ℝ ↦
        t⁻¹ * (surplusFun ε P (waitUtilityNoOptOut uBar α w₀ + t • (fun i ↦ -(α * d i))) -
          surplusFun ε P (waitUtilityNoOptOut uBar α w₀)) :=
    funext fun t ↦ by rw [waitUtilityNoOptOut_add_smul]
  rw [hfun]
  simpa only [neg_mul] using
    tendsto_recessionQuotient_surplusFun hε (waitUtilityNoOptOut uBar α w₀) (fun i ↦ -(α * d i))

/-- Explicit `-α * inf' d` form of the no-opt-out waiting-time recession limit for `α > 0`. -/
theorem tendsto_recessionQuotient_surplus_waitNoOptOut_eq_neg_mul_inf' {I Ω : Type*} [Fintype I]
    [Nonempty I] [MeasurableSpace Ω] {ε : I → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (uBar : I → ℝ) {α : ℝ} (hα : 0 < α) (w₀ d : I → ℝ) :
    Tendsto (fun t : ℝ ↦
        t⁻¹ * (surplusFun ε P (waitUtilityNoOptOut uBar α (w₀ + t • d)) -
          surplusFun ε P (waitUtilityNoOptOut uBar α w₀)))
      atTop (𝓝 (-α * Finset.univ.inf' Finset.univ_nonempty d)) := by
  rw [← sup'_neg_mul_eq_neg_mul_inf' hα.le d]
  exact tendsto_recessionQuotient_surplus_waitNoOptOut hε uBar α w₀ d

/-- Extended-real `TauCeti.recessionFun` of `w ↦ surplusFun ε P (waitUtilityNoOptOut ... w)`
for `α > 0`. -/
theorem recessionFun_surplus_waitNoOptOut {I Ω : Type*} [Fintype I] [Nonempty I]
    [MeasurableSpace Ω] {ε : I → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hε : ∀ j, Integrable (ε j) P) (uBar : I → ℝ) {α : ℝ} (hα : 0 < α) (d : I → ℝ) :
    TauCeti.recessionFun
        (fun w : I → ℝ ↦ (surplusFun ε P (waitUtilityNoOptOut uBar α w) : EReal)) d =
      ((-α * Finset.univ.inf' Finset.univ_nonempty d : ℝ) : EReal) := by
  simp only [waitUtilityNoOptOut_eq_const_add_clm]
  rw [recessionFun_surplusFun_const_add_clm hε _ (waitNoOptOutShiftCLM I α) d]
  have heq : waitNoOptOutShiftCLM I α d = fun i ↦ -α * d i := by
    ext i; change -(α * d i) = -α * d i; ring
  rw [heq, sup'_neg_mul_eq_neg_mul_inf' hα.le d]

end RecessionSlopes

/-! ### 4. Zero Choice Probabilities under Bounded Noise and Non-Vacuity Witness -/

section ZeroChoiceProbAndWitness

/-- If random shocks are almost surely bounded in absolute value by `M` and alternative `j`
strictly dominates `i` with margin `u i + M < u j - M`, then `i` has zero choice probability. -/
theorem remark_zero_choiceProb_of_bounded_noise {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {ε : ι → Ω → ℝ} {P : Measure Ω} {u : ι → ℝ} {M : ℝ}
    (hbound : ∀ᵐ ω ∂P, ∀ j, |ε j ω| ≤ M) {i j : ι} (hlt : u i + M < u j - M) :
    choiceProb ε P u i = 0 :=
  choiceProb_eq_zero_of_ae_abs_le hbound hlt

/-- Wait-time utility specialization of the zero-choice-probability criterion with opt-out. -/
theorem remark_zero_choiceProb_waitWithOptOut {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {ε : Option I → Ω → ℝ} {P : Measure Ω} {uBar₀ : ℝ} {uBar : I → ℝ} {α : ℝ} {w : I → ℝ}
    {M : ℝ} (hbound : ∀ᵐ ω ∂P, ∀ j, |ε j ω| ≤ M) {i : I}
    (hdom : (uBar i - α * w i + M < uBar₀ - M) ∨
      ∃ j : I, uBar i - α * w i + M < uBar j - α * w j - M) :
    choiceProb ε P (waitUtilityWithOptOut uBar₀ uBar α w) (some i) = 0 := by
  rcases hdom with h0 | ⟨j, hj⟩
  · exact choiceProb_eq_zero_of_ae_abs_le hbound (j := none) (by simpa using h0)
  · exact choiceProb_eq_zero_of_ae_abs_le hbound (j := some j) (by simpa using hj)

/-- Product of independent centered uniform laws on `(-1, 1)` over `Fin 2`. -/
def centeredUniformFin2Measure : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure (-1) 1

/-- Definitional expansion of `centeredUniformFin2Measure`. -/
theorem centeredUniformFin2Measure_def :
    centeredUniformFin2Measure =
      Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure (-1) 1 := by rfl

/-- Non-vacuity witness on `Fin 2` with independent centered uniform shocks on `(-1, 1)`:
the shocks are integrable with mean zero, tie-free, yield a convex `C¹` expected surplus, and
attain exact boundary choice probabilities `choiceProb = 0` and `choiceProb = 1` at `![0, 3]`. -/
theorem fin2_centeredUniform_witness :
    IsProbabilityMeasure centeredUniformFin2Measure ∧
      (∀ j : Fin 2, Integrable (fun x : Fin 2 → ℝ ↦ x j) centeredUniformFin2Measure) ∧
      (∀ j : Fin 2, ∫ x : Fin 2 → ℝ, x j ∂centeredUniformFin2Measure = 0) ∧
      IsTieFree (fun j (x : Fin 2 → ℝ) ↦ x j) centeredUniformFin2Measure ∧
      ConvexOn ℝ Set.univ
        (surplusFun (fun j (x : Fin 2 → ℝ) ↦ x j) centeredUniformFin2Measure) ∧
      ContDiff ℝ 1
        (surplusFun (fun j (x : Fin 2 → ℝ) ↦ x j) centeredUniformFin2Measure) ∧
      choiceProb (fun j (x : Fin 2 → ℝ) ↦ x j) centeredUniformFin2Measure ![0, 3] 0 = 0 ∧
      choiceProb (fun j (x : Fin 2 → ℝ) ↦ x j) centeredUniformFin2Measure ![0, 3] 1 = 1 := by
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  have hν_prob : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let μ : Measure (Fin 2 → ℝ) := centeredUniformFin2Measure
  let ε : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j x ↦ x j
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [show μ = Measure.pi fun _ : Fin 2 ↦ ν from centeredUniformFin2Measure_def]
    infer_instance
  have hmp : ∀ j : Fin 2, MeasurePreserving (ε j) μ ν := fun j ↦ by
    rw [show μ = Measure.pi fun _ : Fin 2 ↦ ν from centeredUniformFin2Measure_def]
    exact measurePreserving_eval (fun _ : Fin 2 ↦ ν) j
  have hint : ∀ j : Fin 2, Integrable (ε j) μ := fun j ↦ (hmp j).hasLaw.integrable
    (TauCeti.Probability.integrable_uniformMeasure
      (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
  have hmean : ∀ j : Fin 2, ∫ x, ε j x ∂μ = 0 := fun j ↦ by
    change ∫ x, id (ε j x) ∂μ = 0
    rw [← integral_map (hmp j).aemeasurable aestronglyMeasurable_id, (hmp j).hasLaw.map_eq]
    simpa [ν] using TauCeti.Probability.integral_id_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  have hind : iIndepFun ε μ := by
    rw [show μ = Measure.pi fun _ : Fin 2 ↦ ν from centeredUniformFin2Measure_def]
    exact iIndepFun_pi (X := fun _ : Fin 2 ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hno : ∀ j : Fin 2, NullSingletonClass (μ.map (ε j)) := fun j ↦ by
    rw [(hmp j).hasLaw.map_eq]
    refine ⟨fun x ↦ ?_⟩
    have hvol0 : volume ({x} ∩ Set.Ioc (-1 : ℝ) 1) = 0 :=
      measure_mono_null Set.inter_subset_left Real.volume_singleton
    rw [TauCeti.Probability.uniformMeasure_apply, hvol0, mul_zero]
  have htie : IsTieFree ε μ :=
    IsTieFree.of_pairwise_indepFun_noAtoms (fun j ↦ (measurable_pi_apply j).aemeasurable)
      (fun _ _ hij ↦ hind.indepFun hij) hno
  have hbound : ∀ᵐ x ∂μ, ∀ j : Fin 2, |ε j x| ≤ 1 := by
    rw [ae_all_iff]; intro j
    exact (hmp j).quasiMeasurePreserving.ae (by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with y hy
      exact abs_le.2 ⟨by linarith [hy.1], hy.2⟩)
  have hp0 : choiceProb ε μ ![0, 3] 0 = 0 :=
    remark_zero_choiceProb_of_bounded_noise hbound (i := 0) (j := 1) (M := 1) (by norm_num)
  have hsum := sum_choiceProb (fun j ↦ (measurable_pi_apply j).aemeasurable) htie ![0, 3]
  have hp1 : choiceProb ε μ ![0, 3] 1 = 1 := by
    rw [Fin.sum_univ_two, hp0, zero_add] at hsum; exact hsum
  exact ⟨hμ_prob, hint, hmean, htie, convexOn_univ_surplusFun hint,
    contDiff_one_surplusFun hint htie, hp0, hp1⟩

end ZeroChoiceProbAndWitness

end Papers.arxiv_2306_16256
