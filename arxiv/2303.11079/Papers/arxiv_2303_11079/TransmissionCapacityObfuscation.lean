module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir Dvorkin, Audun Botterud,
"Differentially Private Algorithms for Synthetic Power System Datasets",
arXiv:2303.11079 (v1), https://arxiv.org/abs/2303.11079.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_11079.DcOpf

/-!
# Differentially Private Transmission Capacity Obfuscation (TCO) Algorithm

This module formalizes Section IV.A--B, Section V.B, and Appendix C of Dvorkin and Botterud
(`arXiv:2303.11079v1`) over standard Lean axioms.

## Source correspondence

From `main.tex`, Section IV (lines 366--433), Section V.B (line
519), and Appendix C (`\label{app:th_OPF}`, lines 570--578):

- **Algorithm 2** (`\label{alg:OPF}`, lines 385--409): `tcoInitMeasure`, `tcoScore`,
  `abs_tcoScore_sub_le`, `measurable_tcoScore`, three Step 2 kernels (`tcoSelectModelExpMeasure`,
  `tcoSelectModelRnmMeasure`, `tcoSelectModelLiteralRnmMeasure`), `tcoWorstCostMeasure`,
  `tcoBilevelFeasible`, `tcoBilevelObj`, `TcoState`, `tcoStepKernelWith`, `tcoIterMeasureWith`,
  `tcoMechanismWith`, `tcoMechanism`, `tcoMechanismRnm`, `tcoMechanismLiteralRnm`.
- **Theorem 6** (`\label{th:DP_OPF}`, line 425) and Appendix C (lines 570--578):
  `isAlphaDPOn_tcoIterMeasureWith`, `isAlphaDPOn_tcoMechanism`, `isAlphaDPOn_tcoMechanism_of_split`,
  `isAlphaDP_tcoMechanism`, `isAlphaDPOn_tcoMechanismRnm`, `isAlphaDPOn_tcoMechanismRnm_of_split`,
  `isAlphaDPOn_tcoMechanismLiteralRnm`, `isAlphaDPOn_tcoMechanismLiteralRnm_of_split`.
- **Remark 1** (line 431): `tcoNoisyScoreMeasure`, `isAlphaDPOn_tcoNoisyScoreMeasure`,
  `two_mul_le_mul_of_two_le`, `two_mul_lt_mul_of_two_lt`, `three_mul_lt_mul_of_three_lt`,
  `tcoSelectModelExpMeasure_eq_dirac_of_one`, `tcoSelectModelRnmMeasure_eq_dirac_of_one`.
- **Section V.B Eq. (8)** (line 519): `meanRelativeSuboptimality`,
  `meanRelativeSuboptimality_nonneg`, `meanRelativeSuboptimality_eq_zero_of_cost_eq`.

## Formalization Notes

Algorithm 2 Step 2 (`main.tex:394, 415`) applies Report-Noisy-Max with Laplace scale
$\overline{c}\alpha / \varepsilon_2$ to a non-monotonic score, achieving $(2\varepsilon_2)$-DP
($\varepsilon_1 + 3 T \varepsilon_2$ overall, $\varepsilon$-DP for $\varepsilon_2 = \varepsilon /
(6T)$), whereas the exponential mechanism (Appendix C, `main.tex:574`) and repaired
Report-Noisy-Max (scale $2\overline{c}\alpha / \varepsilon_2$) achieve $\varepsilon_2$-DP per step
and $\varepsilon_1 + 2 T \varepsilon_2$ overall. See `OpfWitnesses.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_11079

open InformationTheory MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal

variable {m n e : ℕ}

/-! ### Step 1 initialization and Step 2 score function -/

/-- Step 1 initialization: $\overline{\varphi}^0 = f + \mathrm{Lap}(\alpha / \varepsilon_1)^e$. -/
noncomputable def tcoInitMeasure (α ε₁ : ℝ) (f : Fin e → ℝ) : Measure (Fin e → ℝ) :=
  laplacePiMeasure f (α / ε₁)

/-- Evaluation formula for `tcoInitMeasure`. -/
@[simp, grind =]
lemma tcoInitMeasure_apply (α ε₁ : ℝ) (f : Fin e → ℝ) :
    tcoInitMeasure α ε₁ f = laplacePiMeasure f (α / ε₁) := by rfl

/-- For $\alpha > 0$ and $\varepsilon_1 > 0$, `tcoInitMeasure α ε₁ f` is a probability measure. -/
theorem isProbabilityMeasure_tcoInitMeasure {α ε₁ : ℝ} (hα : 0 < α) (hε₁ : 0 < ε₁)
    (f : Fin e → ℝ) : IsProbabilityMeasure (tcoInitMeasure α ε₁ f) :=
  isProbabilityMeasure_laplacePiMeasure (div_pos hα hε₁) f

/-- Step 1 satisfies $\varepsilon_1$-differential privacy on any domain $D$. -/
theorem isAlphaDPOn_tcoInitMeasure (D : Set (Fin e → ℝ)) {α ε₁ : ℝ}
    (hα : 0 < α) (hε₁ : 0 < ε₁) : IsAlphaDPOn D α ε₁ (tcoInitMeasure α ε₁) :=
  (isAlphaDP_laplaceId hα hε₁).isAlphaDPOn D

/-- Step 2 discrepancy score
$\Delta \mathcal{C}_i = |\mathcal{C}_i(f) - \mathcal{C}_i^R(\varphi_{\mathrm{prev}})|$. -/
noncomputable def tcoScore (pop : Fin m → DcOpfModel n e) (ψ : ℝ)
    (φPrev f : Fin e → ℝ) (i : Fin m) : ℝ :=
  |dcOpfCost (pop i) f - relaxedDcOpfCost (pop i) ψ φPrev|

/-- Evaluation formula for `tcoScore`. -/
@[simp, grind =]
lemma tcoScore_apply (pop : Fin m → DcOpfModel n e) (ψ : ℝ) (φPrev f : Fin e → ℝ) (i : Fin m) :
    tcoScore pop ψ φPrev f i = |dcOpfCost (pop i) f - relaxedDcOpfCost (pop i) ψ φPrev| := by rfl

/-- Under population sensitivity on $D$, `tcoScore` has sensitivity $\overline{c}\alpha$ in $f$. -/
theorem abs_tcoScore_sub_le {D : Set (Fin e → ℝ)} {pop : Fin m → DcOpfModel n e}
    {α cBar : ℝ} (hsens : HasOpfPopulationSensitivityOn D pop α cBar) (ψ : ℝ)
    (φPrev : Fin e → ℝ) {f f' : Fin e → ℝ} (hf : f ∈ D) (hf' : f' ∈ D)
    (hAdj : AlphaAdjacent α f f') (i : Fin m) :
    |tcoScore pop ψ φPrev f i - tcoScore pop ψ φPrev f' i| ≤ cBar * α := by
  simp only [tcoScore_apply]
  calc |(|dcOpfCost (pop i) f - relaxedDcOpfCost (pop i) ψ φPrev| -
          |dcOpfCost (pop i) f' - relaxedDcOpfCost (pop i) ψ φPrev|)|
      ≤ |(dcOpfCost (pop i) f - relaxedDcOpfCost (pop i) ψ φPrev) -
          (dcOpfCost (pop i) f' - relaxedDcOpfCost (pop i) ψ φPrev)| :=
        abs_abs_sub_abs_le_abs_sub _ _
    _ = |dcOpfCost (pop i) f - dcOpfCost (pop i) f'| := by ring_nf
    _ ≤ cBar * α := (hasOpfPopulationSensitivityOn_iff.mp hsens) hf hf' hAdj i

/-- For $\psi \ge 0$, `φPrev ↦ tcoScore pop ψ φPrev f i` is measurable. -/
theorem measurable_tcoScore (pop : Fin m → DcOpfModel n e) {ψ : ℝ} (hψ : 0 ≤ ψ)
    (f : Fin e → ℝ) (i : Fin m) :
    Measurable (fun φPrev : Fin e → ℝ ↦ tcoScore pop ψ φPrev f i) :=
  (continuous_abs.comp (continuous_const.sub (continuous_relaxedDcOpfCost (pop i) hψ))).measurable

/-! ### Step 2 model selection kernels (Exponential, Repaired RNM, and Literal RNM) -/

private lemma measurable_reportNoisyMaxMeasure_comp {α : Type*} [MeasurableSpace α] [NeZero m]
    {u : α → Fin m → ℝ} (hu : Measurable u) {b : ℝ} (hb : 0 < b) :
    Measurable (fun x : α ↦ reportNoisyMaxMeasure (u x) b) := by
  have _ : IsProbabilityMeasure (laplacePiMeasure (0 : Fin m → ℝ) b) :=
    isProbabilityMeasure_laplacePiMeasure hb 0
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  let F : α × (Fin m → ℝ) → Fin m := fun xz ↦ argmaxIndex (xz.2 + u xz.1)
  have hFm : Measurable F :=
    measurable_argmaxIndex.comp (measurable_snd.add (hu.comp measurable_fst))
  have hEq : (fun x : α ↦ reportNoisyMaxMeasure (u x) b E) =
      fun x ↦ ∫⁻ z, E.indicator (1 : Fin m → ℝ≥0∞) (F (x, z))
        ∂(laplacePiMeasure (0 : Fin m → ℝ) b) := by
    ext x
    have hadd : laplacePiMeasure (u x) b = (laplacePiMeasure (0 : Fin m → ℝ) b).map (· + u x) := by
      rw [laplacePiMeasure_map_add_const, zero_add]
    have hFx : Measurable (fun z : Fin m → ℝ ↦ F (x, z)) :=
      hFm.comp (measurable_const.prodMk measurable_id)
    rw [reportNoisyMaxMeasure_def, hadd,
      Measure.map_map measurable_argmaxIndex (measurable_add_const (u x))]
    change ((laplacePiMeasure (0 : Fin m → ℝ) b).map fun z ↦ F (x, z)) E = _
    rw [Measure.map_apply hFx hE, ← lintegral_indicator_one (hFx hE)]; rfl
  rw [hEq]; exact ((measurable_one.indicator hE).comp hFm).lintegral_prod_right'

/-- Step 2 selection kernel via the exponential mechanism (sensitivity $\overline{c}\alpha$,
budget $\varepsilon_2$). -/
noncomputable def tcoSelectModelExpMeasure [NeZero m] (pop : Fin m → DcOpfModel n e)
    (ψ α cBar ε₂ : ℝ) (φPrev f : Fin e → ℝ) : Measure (Fin m) :=
  expMechanismMeasure (fun f' i ↦ tcoScore pop ψ φPrev f' i) (cBar * α) ε₂ f

/-- Evaluation formula for `tcoSelectModelExpMeasure`. -/
@[grind =]
lemma tcoSelectModelExpMeasure_apply [NeZero m] (pop : Fin m → DcOpfModel n e)
    (ψ α cBar ε₂ : ℝ) (φPrev f : Fin e → ℝ) :
    tcoSelectModelExpMeasure pop ψ α cBar ε₂ φPrev f =
      expMechanismMeasure (fun f' i ↦ tcoScore pop ψ φPrev f' i) (cBar * α) ε₂ f := by rfl

/-- `tcoSelectModelExpMeasure` is a probability measure on `Fin m`. -/
theorem isProbabilityMeasure_tcoSelectModelExpMeasure [NeZero m] (pop : Fin m → DcOpfModel n e)
    (ψ α cBar ε₂ : ℝ) (φPrev f : Fin e → ℝ) :
    IsProbabilityMeasure (tcoSelectModelExpMeasure pop ψ α cBar ε₂ φPrev f) := by
  rw [tcoSelectModelExpMeasure_apply]; infer_instance

/-- For $\psi \ge 0$, `φPrev ↦ tcoSelectModelExpMeasure pop ψ α cBar ε₂ φPrev f` is measurable. -/
theorem measurable_tcoSelectModelExpMeasure [NeZero m] (pop : Fin m → DcOpfModel n e)
    {ψ : ℝ} (hψ : 0 ≤ ψ) (α cBar ε₂ : ℝ) (f : Fin e → ℝ) :
    Measurable (fun φPrev : Fin e → ℝ ↦ tcoSelectModelExpMeasure pop ψ α cBar ε₂ φPrev f) := by
  refine Measure.measurable_of_measurable_coe _ fun E _ ↦ ?_
  have hwt : ∀ i : Fin m, Measurable (fun φPrev : Fin e → ℝ ↦
      Real.exp (ε₂ * tcoScore pop ψ φPrev f i / (2 * (cBar * α)))) := fun i ↦
    Real.measurable_exp.comp
      ((measurable_const.mul (measurable_tcoScore pop hψ f i)).div_const (2 * (cBar * α)))
  have hZ : Measurable (fun φPrev : Fin e → ℝ ↦
      expMechanismZ (fun f' i ↦ tcoScore pop ψ φPrev f' i) (cBar * α) ε₂ f) := by
    simp only [expMechanismZ_apply]; exact Finset.measurable_sum Finset.univ fun i _ ↦ hwt i
  have hsing : ∀ k : Fin m, Measurable (fun φPrev : Fin e → ℝ ↦
      tcoSelectModelExpMeasure pop ψ α cBar ε₂ φPrev f {k}) := fun k ↦ by
    have hEq : (fun φPrev : Fin e → ℝ ↦
        tcoSelectModelExpMeasure pop ψ α cBar ε₂ φPrev f {k}) = fun φPrev ↦
        ENNReal.ofReal (expMechanism (fun f' i ↦ tcoScore pop ψ φPrev f' i) (cBar * α) ε₂ f k) := by
      ext φPrev
      rw [tcoSelectModelExpMeasure_apply, expMechanismMeasure_apply,
        ((expMechanism_isDiscreteMarkovKernel (fun f' i ↦ tcoScore pop ψ φPrev f' i)
          (cBar * α) ε₂) f).toMeasure_toPMF_singleton k]
    rw [hEq]; refine ENNReal.measurable_ofReal.comp ?_
    simp only [expMechanism_apply]; exact (hwt k).div hZ
  classical
  let S : Finset (Fin m) := Finset.univ.filter (· ∈ E)
  have hEeq : (fun φPrev : Fin e → ℝ ↦ tcoSelectModelExpMeasure pop ψ α cBar ε₂ φPrev f E) =
      fun φPrev ↦ ∑ k ∈ S, tcoSelectModelExpMeasure pop ψ α cBar ε₂ φPrev f {k} := by
    ext φPrev
    rw [show E = ⋃ k ∈ S, ({k} : Set (Fin m)) by ext k; simp [S],
      measure_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
        (fun _ _ ↦ measurableSet_singleton _)]
  rw [hEeq]; exact Finset.measurable_sum S fun k _ ↦ hsing k

/-- Exponential-mechanism Step 2 privacy: $\varepsilon_2$-DP on $D$. -/
theorem isAlphaDPOn_tcoSelectModelExpMeasure [NeZero m] {D : Set (Fin e → ℝ)}
    {pop : Fin m → DcOpfModel n e} {ψ α cBar ε₂ : ℝ} (hα : 0 < α) (hcBar : 0 < cBar)
    (hε₂ : 0 ≤ ε₂) (hsens : HasOpfPopulationSensitivityOn D pop α cBar) (φPrev : Fin e → ℝ) :
    IsAlphaDPOn D α ε₂ (tcoSelectModelExpMeasure pop ψ α cBar ε₂ φPrev) :=
  isAlphaDPOn_expMechanismMeasure (mul_pos hcBar hα) hε₂
    (fun _ _ h₁ h₂ hAdj i ↦ abs_tcoScore_sub_le hsens ψ φPrev h₁ h₂ hAdj i)

/-- Step 2 selection kernel via repaired Report-Noisy-Max (scale $2\overline{c}\alpha /
\varepsilon_2$). -/
noncomputable def tcoSelectModelRnmMeasure [NeZero m] (pop : Fin m → DcOpfModel n e)
    (ψ α cBar ε₂ : ℝ) (φPrev f : Fin e → ℝ) : Measure (Fin m) :=
  reportNoisyMaxMeasure (tcoScore pop ψ φPrev f) (2 * (cBar * α) / ε₂)

/-- Evaluation formula for `tcoSelectModelRnmMeasure`. -/
@[grind =]
lemma tcoSelectModelRnmMeasure_apply [NeZero m] (pop : Fin m → DcOpfModel n e)
    (ψ α cBar ε₂ : ℝ) (φPrev f : Fin e → ℝ) :
    tcoSelectModelRnmMeasure pop ψ α cBar ε₂ φPrev f =
      reportNoisyMaxMeasure (tcoScore pop ψ φPrev f) (2 * (cBar * α) / ε₂) := by rfl

/-- `tcoSelectModelRnmMeasure` is a probability measure on `Fin m`. -/
theorem isProbabilityMeasure_tcoSelectModelRnmMeasure [NeZero m] (pop : Fin m → DcOpfModel n e)
    (ψ : ℝ) {α cBar ε₂ : ℝ} (hα : 0 < α) (hcBar : 0 < cBar) (hε₂ : 0 < ε₂)
    (φPrev f : Fin e → ℝ) :
    IsProbabilityMeasure (tcoSelectModelRnmMeasure pop ψ α cBar ε₂ φPrev f) :=
  isProbabilityMeasure_reportNoisyMaxMeasure
    (div_pos (mul_pos two_pos (mul_pos hcBar hα)) hε₂) (tcoScore pop ψ φPrev f)

/-- For $\psi \ge 0$, `φPrev ↦ tcoSelectModelRnmMeasure pop ψ α cBar ε₂ φPrev f` is measurable. -/
theorem measurable_tcoSelectModelRnmMeasure [NeZero m] (pop : Fin m → DcOpfModel n e)
    {ψ α cBar ε₂ : ℝ} (hψ : 0 ≤ ψ) (hα : 0 < α) (hcBar : 0 < cBar) (hε₂ : 0 < ε₂)
    (f : Fin e → ℝ) :
    Measurable (fun φPrev : Fin e → ℝ ↦ tcoSelectModelRnmMeasure pop ψ α cBar ε₂ φPrev f) :=
  measurable_reportNoisyMaxMeasure_comp
    (measurable_pi_iff.mpr fun i ↦ measurable_tcoScore pop hψ f i)
    (div_pos (mul_pos two_pos (mul_pos hcBar hα)) hε₂)

/-- Repaired Report-Noisy-Max Step 2 privacy: $\varepsilon_2$-DP on $D$. -/
theorem isAlphaDPOn_tcoSelectModelRnmMeasure [NeZero m] {D : Set (Fin e → ℝ)}
    {pop : Fin m → DcOpfModel n e} {ψ α cBar ε₂ : ℝ} (hα : 0 < α) (hcBar : 0 < cBar)
    (hε₂ : 0 < ε₂) (hsens : HasOpfPopulationSensitivityOn D pop α cBar) (φPrev : Fin e → ℝ) :
    IsAlphaDPOn D α ε₂ (tcoSelectModelRnmMeasure pop ψ α cBar ε₂ φPrev) :=
  isAlphaDPOn_reportNoisyMaxMeasure (mul_pos hcBar hα) hε₂
    (fun _ _ h₁ h₂ hAdj i ↦ abs_tcoScore_sub_le hsens ψ φPrev h₁ h₂ hAdj i)

/-- Step 2 selection kernel via literal Report-Noisy-Max (scale $\overline{c}\alpha /
\varepsilon_2$). -/
noncomputable def tcoSelectModelLiteralRnmMeasure [NeZero m] (pop : Fin m → DcOpfModel n e)
    (ψ α cBar ε₂ : ℝ) (φPrev f : Fin e → ℝ) : Measure (Fin m) :=
  reportNoisyMaxMeasure (tcoScore pop ψ φPrev f) (cBar * α / ε₂)

/-- Evaluation formula for `tcoSelectModelLiteralRnmMeasure`. -/
@[grind =]
lemma tcoSelectModelLiteralRnmMeasure_apply [NeZero m] (pop : Fin m → DcOpfModel n e)
    (ψ α cBar ε₂ : ℝ) (φPrev f : Fin e → ℝ) :
    tcoSelectModelLiteralRnmMeasure pop ψ α cBar ε₂ φPrev f =
      reportNoisyMaxMeasure (tcoScore pop ψ φPrev f) (cBar * α / ε₂) := by rfl

/-- `tcoSelectModelLiteralRnmMeasure` is a probability measure on `Fin m`. -/
theorem isProbabilityMeasure_tcoSelectModelLiteralRnmMeasure [NeZero m]
    (pop : Fin m → DcOpfModel n e) (ψ : ℝ) {α cBar ε₂ : ℝ} (hα : 0 < α) (hcBar : 0 < cBar)
    (hε₂ : 0 < ε₂) (φPrev f : Fin e → ℝ) :
    IsProbabilityMeasure (tcoSelectModelLiteralRnmMeasure pop ψ α cBar ε₂ φPrev f) :=
  isProbabilityMeasure_reportNoisyMaxMeasure
    (div_pos (mul_pos hcBar hα) hε₂) (tcoScore pop ψ φPrev f)

/-- For $\psi \ge 0$, `φPrev ↦ tcoSelectModelLiteralRnmMeasure pop ψ α cBar ε₂ φPrev f` is
measurable. -/
theorem measurable_tcoSelectModelLiteralRnmMeasure [NeZero m] (pop : Fin m → DcOpfModel n e)
    {ψ α cBar ε₂ : ℝ} (hψ : 0 ≤ ψ) (hα : 0 < α) (hcBar : 0 < cBar) (hε₂ : 0 < ε₂)
    (f : Fin e → ℝ) :
    Measurable (fun φPrev : Fin e → ℝ ↦
      tcoSelectModelLiteralRnmMeasure pop ψ α cBar ε₂ φPrev f) :=
  measurable_reportNoisyMaxMeasure_comp
    (measurable_pi_iff.mpr fun i ↦ measurable_tcoScore pop hψ f i)
    (div_pos (mul_pos hcBar hα) hε₂)

/-- Literal Report-Noisy-Max Step 2 privacy: $(2\varepsilon_2)$-DP on $D$. -/
theorem isAlphaDPOn_tcoSelectModelLiteralRnmMeasure [NeZero m] {D : Set (Fin e → ℝ)}
    {pop : Fin m → DcOpfModel n e} {ψ α cBar ε₂ : ℝ} (hα : 0 < α) (hcBar : 0 < cBar)
    (hε₂ : 0 < ε₂) (hsens : HasOpfPopulationSensitivityOn D pop α cBar) (φPrev : Fin e → ℝ) :
    IsAlphaDPOn D α (2 * ε₂) (tcoSelectModelLiteralRnmMeasure pop ψ α cBar ε₂ φPrev) := by
  have hδ : 0 < cBar * α := mul_pos hcBar hα
  have heq : 2 * (cBar * α) / (cBar * α / ε₂) = 2 * ε₂ := by field_simp [hδ.ne', hε₂.ne']
  simpa [tcoSelectModelLiteralRnmMeasure, heq] using
    isAlphaDPOn_reportNoisyMaxMeasure_of_scale hδ.le (div_pos hδ hε₂)
      (fun _ _ h₁ h₂ hAdj i ↦ abs_tcoScore_sub_le hsens ψ φPrev h₁ h₂ hAdj i)

/-! ### Step 3 worst-case cost query and Step 4 bilevel post-processing -/

/-- Step 3 worst-case cost release:
$\overline{\mathcal{C}}_t = \mathcal{C}_k(f) + \mathrm{Lap}(\overline{c}\alpha / \varepsilon_2)$. -/
noncomputable def tcoWorstCostMeasure (pop : Fin m → DcOpfModel n e)
    (α cBar ε₂ : ℝ) (k : Fin m) (f : Fin e → ℝ) : Measure ℝ :=
  TauCeti.Probability.laplaceMeasure (dcOpfCost (pop k) f) (cBar * α / ε₂)

/-- Evaluation formula for `tcoWorstCostMeasure`. -/
@[simp, grind =]
lemma tcoWorstCostMeasure_apply (pop : Fin m → DcOpfModel n e) (α cBar ε₂ : ℝ) (k : Fin m)
    (f : Fin e → ℝ) :
    tcoWorstCostMeasure pop α cBar ε₂ k f =
      TauCeti.Probability.laplaceMeasure (dcOpfCost (pop k) f) (cBar * α / ε₂) := by rfl

/-- `tcoWorstCostMeasure pop α cBar ε₂ k f` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_tcoWorstCostMeasure (pop : Fin m → DcOpfModel n e)
    {α cBar ε₂ : ℝ} (hα : 0 < α) (hcBar : 0 < cBar) (hε₂ : 0 < ε₂) (k : Fin m) (f : Fin e → ℝ) :
    IsProbabilityMeasure (tcoWorstCostMeasure pop α cBar ε₂ k f) :=
  TauCeti.Probability.isProbabilityMeasure_laplaceMeasure
    (div_pos (mul_pos hcBar hα) hε₂) (dcOpfCost (pop k) f)

/-- Step 3 privacy: $\varepsilon_2$-DP on $D$ under population sensitivity. -/
theorem isAlphaDPOn_tcoWorstCostMeasure {D : Set (Fin e → ℝ)} {pop : Fin m → DcOpfModel n e}
    {α cBar ε₂ : ℝ} (hα : 0 < α) (hcBar : 0 < cBar) (hε₂ : 0 < ε₂)
    (hsens : HasOpfPopulationSensitivityOn D pop α cBar) (k : Fin m) :
    IsAlphaDPOn D α ε₂ (tcoWorstCostMeasure pop α cBar ε₂ k) :=
  isAlphaDPOn_laplaceMeasure (mul_pos hcBar hα) hε₂
    (fun _ _ h₁ h₂ hAdj ↦ (hasOpfPopulationSensitivityOn_iff.mp hsens) h₁ h₂ hAdj k)

/-- Step 4 bilevel feasibility: $\varphi$ is DC-OPF feasible for every selected model $k^\tau$. -/
def tcoBilevelFeasible (pop : Fin m → DcOpfModel n e) {t : ℕ}
    (kHist : Fin t → Fin m) (φ : Fin e → ℝ) : Prop :=
  ∀ τ : Fin t, (dcOpfFeasibleSet (pop (kHist τ)) φ).Nonempty

/-- Characterization of `tcoBilevelFeasible`. -/
@[simp, grind =]
lemma tcoBilevelFeasible_iff {pop : Fin m → DcOpfModel n e} {t : ℕ} {kHist : Fin t → Fin m}
    {φ : Fin e → ℝ} :
    tcoBilevelFeasible pop kHist φ ↔
      ∀ τ : Fin t, (dcOpfFeasibleSet (pop (kHist τ)) φ).Nonempty := Iff.rfl

/-- Under population feasibility on $D$, any $f \in D$ satisfies `tcoBilevelFeasible`. -/
theorem tcoBilevelFeasible_of_isOpfPopulationFeasible {D : Set (Fin e → ℝ)}
    {pop : Fin m → DcOpfModel n e} (hfeas : IsOpfPopulationFeasible D pop) {f : Fin e → ℝ}
    (hf : f ∈ D) {t : ℕ} (kHist : Fin t → Fin m) : tcoBilevelFeasible pop kHist f :=
  fun τ ↦ (isOpfPopulationFeasible_iff.mp hfeas) f hf (kHist τ)

/-- Step 4 bilevel post-processing objective
$\sum_{\tau=1}^t |\overline{\mathcal{C}}_\tau - \mathcal{C}_{k^\tau}(\varphi)| +
\|\varphi - \varphi_{\mathrm{prev}}\|_2$. -/
noncomputable def tcoBilevelObj (pop : Fin m → DcOpfModel n e) {t : ℕ}
    (kHist : Fin t → Fin m) (cHatHist : Fin t → ℝ) (φPrev φ : Fin e → ℝ) : ℝ :=
  (∑ τ : Fin t, |cHatHist τ - dcOpfCost (pop (kHist τ)) φ|) + ‖WithLp.toLp 2 (φ - φPrev)‖

/-- Evaluation formula for `tcoBilevelObj`. -/
@[simp, grind =]
lemma tcoBilevelObj_apply (pop : Fin m → DcOpfModel n e) {t : ℕ} (kHist : Fin t → Fin m)
    (cHatHist : Fin t → ℝ) (φPrev φ : Fin e → ℝ) :
    tcoBilevelObj pop kHist cHatHist φPrev φ =
      (∑ τ : Fin t, |cHatHist τ - dcOpfCost (pop (kHist τ)) φ|) +
        ‖WithLp.toLp 2 (φ - φPrev)‖ := by rfl

/-- The Step 4 bilevel post-processing objective `tcoBilevelObj` is nonnegative. -/
theorem tcoBilevelObj_nonneg (pop : Fin m → DcOpfModel n e) {t : ℕ} (kHist : Fin t → Fin m)
    (cHatHist : Fin t → ℝ) (φPrev φ : Fin e → ℝ) :
    0 ≤ tcoBilevelObj pop kHist cHatHist φPrev φ :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _)

/-! ### Unified $T$-iteration TCO mechanism and privacy guarantees -/

/-- Adaptive TCO state after $t$ iterations: current synthetic line limits paired with the
history $(k^\tau, \overline{\mathcal{C}}_\tau)_{\tau=1}^t$. -/
abbrev TcoState (e m t : ℕ) : Type := (Fin e → ℝ) × (Fin t → (Fin m × ℝ))

/-- Family of Step 4 post-processing update maps indexed by iteration $t$. -/
abbrev TcoPost (e m : ℕ) : Type := ∀ t : ℕ, TcoState e m t → Fin m → ℝ → (Fin e → ℝ)

/-- Joint measurability of a Step 4 post-processing update family `post`. -/
abbrev TcoPostMeasurable (post : TcoPost e m) : Prop :=
  ∀ t : ℕ, ∀ k : Fin m, Measurable (fun sc : TcoState e m t × ℝ ↦ post t sc.1 k sc.2)

/-- Unified single-iteration adaptive kernel parameterized by `selectModel` and `post`. -/
noncomputable def tcoStepKernelWith
    (selectModel : (Fin e → ℝ) → (Fin e → ℝ) → Measure (Fin m))
    (pop : Fin m → DcOpfModel n e) (α cBar ε₂ : ℝ) {t : ℕ}
    (post : TcoState e m t → Fin m → ℝ → (Fin e → ℝ)) (f : Fin e → ℝ)
    (s : TcoState e m t) : Measure (TcoState e m (t + 1)) :=
  (selectModel s.1 f).bind fun k ↦
    (tcoWorstCostMeasure pop α cBar ε₂ k f).map fun cHat ↦
      (post s k cHat, (Fin.snoc s.2 (k, cHat) : Fin (t + 1) → (Fin m × ℝ)))

private lemma measurable_snoc_history {t : ℕ} (k : Fin m) :
    Measurable (fun sc : TcoState e m t × ℝ ↦
      (Fin.snoc sc.1.2 (k, sc.2) : Fin (t + 1) → (Fin m × ℝ))) := by
  rw [measurable_pi_iff]; intro i
  induction i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; fun_prop
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)

private lemma measurable_step_map {t : ℕ} {post : TcoState e m t → Fin m → ℝ → (Fin e → ℝ)}
    (hpost : ∀ k : Fin m, Measurable (fun sc : TcoState e m t × ℝ ↦ post sc.1 k sc.2))
    (s : TcoState e m t) (k : Fin m) :
    Measurable (fun cHat : ℝ ↦
      (post s k cHat, (Fin.snoc s.2 (k, cHat) : Fin (t + 1) → (Fin m × ℝ)))) :=
  ((hpost k).comp (measurable_const.prodMk measurable_id)).prodMk
    ((measurable_snoc_history k).comp (measurable_const.prodMk measurable_id))

private lemma measurable_init_state :
    Measurable (fun φ0 : Fin e → ℝ ↦ (φ0, (Fin.elim0 : Fin 0 → (Fin m × ℝ)))) :=
  measurable_id.prodMk (measurable_pi_iff.mpr fun i ↦ Fin.elim0 i)

/-- `tcoStepKernelWith` is a probability measure whenever `selectModel` is probability-valued. -/
theorem isProbabilityMeasure_tcoStepKernelWith
    {selectModel : (Fin e → ℝ) → (Fin e → ℝ) → Measure (Fin m)}
    (hselProb : ∀ φPrev f, IsProbabilityMeasure (selectModel φPrev f))
    (pop : Fin m → DcOpfModel n e) {α cBar ε₂ : ℝ} (hα : 0 < α) (hcBar : 0 < cBar)
    (hε₂ : 0 < ε₂) {t : ℕ} {post : TcoState e m t → Fin m → ℝ → (Fin e → ℝ)}
    (hpost : ∀ k : Fin m, Measurable (fun sc : TcoState e m t × ℝ ↦ post sc.1 k sc.2))
    (f : Fin e → ℝ) (s : TcoState e m t) :
    IsProbabilityMeasure (tcoStepKernelWith selectModel pop α cBar ε₂ post f s) := by
  have _ : IsProbabilityMeasure (selectModel s.1 f) := hselProb s.1 f
  refine isProbabilityMeasure_bind (measurable_of_finite _).aemeasurable (ae_of_all _ fun k ↦ ?_)
  have _ : IsProbabilityMeasure (tcoWorstCostMeasure pop α cBar ε₂ k f) :=
    isProbabilityMeasure_tcoWorstCostMeasure pop hα hcBar hε₂ k f
  exact (Measure.isProbabilityMeasure_map_iff (measurable_step_map hpost s k).aemeasurable).mpr
    inferInstance

/-- Measurability of `tcoStepKernelWith` in the prior state `s`. -/
theorem measurable_tcoStepKernelWith
    {selectModel : (Fin e → ℝ) → (Fin e → ℝ) → Measure (Fin m)}
    (hselMeas : ∀ f, Measurable (fun φPrev ↦ selectModel φPrev f))
    (pop : Fin m → DcOpfModel n e) {α cBar ε₂ : ℝ} (hα : 0 < α) (hcBar : 0 < cBar)
    (hε₂ : 0 < ε₂) {t : ℕ} {post : TcoState e m t → Fin m → ℝ → (Fin e → ℝ)}
    (hpost : ∀ k : Fin m, Measurable (fun sc : TcoState e m t × ℝ ↦ post sc.1 k sc.2))
    (f : Fin e → ℝ) : Measurable (tcoStepKernelWith selectModel pop α cBar ε₂ post f) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  have hsel_sing : ∀ k : Fin m, Measurable (fun s : TcoState e m t ↦ selectModel s.1 f {k}) :=
    fun k ↦ ((Measure.measurable_coe (measurableSet_singleton k)).comp (hselMeas f)).comp
      measurable_fst
  have hmap_meas : ∀ k : Fin m, Measurable (fun s : TcoState e m t ↦
      ((tcoWorstCostMeasure pop α cBar ε₂ k f).map fun cHat ↦
        (post s k cHat, (Fin.snoc s.2 (k, cHat) : Fin (t + 1) → (Fin m × ℝ)))) E) := fun k ↦ by
    have _ : IsProbabilityMeasure (tcoWorstCostMeasure pop α cBar ε₂ k f) :=
      isProbabilityMeasure_tcoWorstCostMeasure pop hα hcBar hε₂ k f
    let F : TcoState e m t × ℝ → TcoState e m (t + 1) :=
      fun sc ↦ (post sc.1 k sc.2, (Fin.snoc sc.1.2 (k, sc.2) : Fin (t + 1) → (Fin m × ℝ)))
    have hFm : Measurable F := (hpost k).prodMk (measurable_snoc_history k)
    have hEq : (fun s : TcoState e m t ↦
        ((tcoWorstCostMeasure pop α cBar ε₂ k f).map fun cHat ↦ F (s, cHat)) E) =
        fun s ↦ ∫⁻ cHat, (E.indicator (1 : TcoState e m (t + 1) → ℝ≥0∞) (F (s, cHat)))
          ∂(tcoWorstCostMeasure pop α cBar ε₂ k f) := by
      ext s
      have hFs : Measurable (fun cHat : ℝ ↦ F (s, cHat)) :=
        hFm.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hFs hE, ← lintegral_indicator_one (hFs hE)]; rfl
    rw [hEq]; exact ((measurable_one.indicator hE).comp hFm).lintegral_prod_right'
  have hbind_eq :
      (fun s : TcoState e m t ↦ tcoStepKernelWith selectModel pop α cBar ε₂ post f s E) =
      fun s ↦ ∑ k : Fin m,
        ((tcoWorstCostMeasure pop α cBar ε₂ k f).map fun cHat ↦
          (post s k cHat, (Fin.snoc s.2 (k, cHat) : Fin (t + 1) → (Fin m × ℝ)))) E *
        selectModel s.1 f {k} := by
    ext s
    rw [tcoStepKernelWith, Measure.bind_apply hE (measurable_of_finite _).aemeasurable,
      lintegral_fintype]
  rw [hbind_eq]; exact Finset.measurable_sum Finset.univ fun k _ ↦ (hmap_meas k).mul (hsel_sing k)

/-- Single-iteration privacy of `tcoStepKernelWith`: $(\varepsilon_{\mathrm{sel}} +
\varepsilon_2)$-DP on $D$. -/
theorem isAlphaDPOn_tcoStepKernelWith {D : Set (Fin e → ℝ)}
    {selectModel : (Fin e → ℝ) → (Fin e → ℝ) → Measure (Fin m)}
    {pop : Fin m → DcOpfModel n e} {α cBar εSel ε₂ : ℝ} (hα : 0 < α) (hcBar : 0 < cBar)
    (hε₂ : 0 < ε₂) (hselDP : ∀ φPrev, IsAlphaDPOn D α εSel (selectModel φPrev))
    (hsens : HasOpfPopulationSensitivityOn D pop α cBar) {t : ℕ}
    {post : TcoState e m t → Fin m → ℝ → (Fin e → ℝ)}
    (hpost : ∀ k : Fin m, Measurable (fun sc : TcoState e m t × ℝ ↦ post sc.1 k sc.2))
    (s : TcoState e m t) :
    IsAlphaDPOn D α (εSel + ε₂)
      (fun f ↦ tcoStepKernelWith selectModel pop α cBar ε₂ post f s) := by
  refine (hselDP s.1).bind (fun _ _ ↦ measurable_of_finite _) (fun f _ k ↦ ?_)
    (fun k ↦ (isAlphaDPOn_tcoWorstCostMeasure hα hcBar hε₂ hsens k).map
      (measurable_step_map hpost s k))
  have _ : IsProbabilityMeasure (tcoWorstCostMeasure pop α cBar ε₂ k f) :=
    isProbabilityMeasure_tcoWorstCostMeasure pop hα hcBar hε₂ k f
  exact (Measure.isProbabilityMeasure_map_iff (measurable_step_map hpost s k).aemeasurable).mpr
    inferInstance

/-- Unified $T$-iteration TCO state distribution parameterized by `selectModel` and `post`. -/
noncomputable def tcoIterMeasureWith
    (selectModel : (Fin e → ℝ) → (Fin e → ℝ) → Measure (Fin m))
    (pop : Fin m → DcOpfModel n e) (α cBar ε₁ ε₂ : ℝ) (post : TcoPost e m)
    (f : Fin e → ℝ) : (T : ℕ) → Measure (TcoState e m T)
  | 0 => (tcoInitMeasure α ε₁ f).map fun φ0 ↦ (φ0, Fin.elim0)
  | t + 1 => (tcoIterMeasureWith selectModel pop α cBar ε₁ ε₂ post f t).bind
      (tcoStepKernelWith selectModel pop α cBar ε₂ (post t) f)

/-- Unified $T$-iteration TCO release mechanism returning $\overline{\varphi}^T$. -/
noncomputable def tcoMechanismWith
    (selectModel : (Fin e → ℝ) → (Fin e → ℝ) → Measure (Fin m))
    (pop : Fin m → DcOpfModel n e) (α cBar ε₁ ε₂ : ℝ) (post : TcoPost e m)
    (T : ℕ) (f : Fin e → ℝ) : Measure (Fin e → ℝ) :=
  (tcoIterMeasureWith selectModel pop α cBar ε₁ ε₂ post f T).map Prod.fst

/-- `tcoIterMeasureWith` is a probability measure for every horizon $T$. -/
theorem isProbabilityMeasure_tcoIterMeasureWith
    {selectModel : (Fin e → ℝ) → (Fin e → ℝ) → Measure (Fin m)}
    (hselMeas : ∀ f, Measurable (fun φPrev ↦ selectModel φPrev f))
    (hselProb : ∀ φPrev f, IsProbabilityMeasure (selectModel φPrev f))
    (pop : Fin m → DcOpfModel n e) {α cBar ε₁ ε₂ : ℝ} (hα : 0 < α) (hcBar : 0 < cBar)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) {post : TcoPost e m} (hpost : TcoPostMeasurable post)
    (f : Fin e → ℝ) :
    ∀ T : ℕ, IsProbabilityMeasure (tcoIterMeasureWith selectModel pop α cBar ε₁ ε₂ post f T)
  | 0 => by
    have _ : IsProbabilityMeasure (tcoInitMeasure α ε₁ f) :=
      isProbabilityMeasure_tcoInitMeasure hα hε₁ f
    exact (Measure.isProbabilityMeasure_map_iff measurable_init_state.aemeasurable).mpr
      inferInstance
  | t + 1 => by
    have _ : IsProbabilityMeasure (tcoIterMeasureWith selectModel pop α cBar ε₁ ε₂ post f t) :=
      isProbabilityMeasure_tcoIterMeasureWith hselMeas hselProb pop hα hcBar hε₁ hε₂ hpost f t
    exact isProbabilityMeasure_bind
      (measurable_tcoStepKernelWith hselMeas pop hα hcBar hε₂ (hpost t) f).aemeasurable
      (ae_of_all _ (isProbabilityMeasure_tcoStepKernelWith hselProb pop hα hcBar hε₂ (hpost t) f))

/-- Unified cumulative privacy for $T$ iterations of `tcoIterMeasureWith`:
$(\varepsilon_1 + T(\varepsilon_{\mathrm{sel}} + \varepsilon_2))$-DP on $D$. -/
theorem isAlphaDPOn_tcoIterMeasureWith {D : Set (Fin e → ℝ)}
    {selectModel : (Fin e → ℝ) → (Fin e → ℝ) → Measure (Fin m)}
    {pop : Fin m → DcOpfModel n e} {α cBar ε₁ εSel ε₂ : ℝ} (hα : 0 < α) (hcBar : 0 < cBar)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hselMeas : ∀ f, Measurable (fun φPrev ↦ selectModel φPrev f))
    (hselProb : ∀ φPrev f, IsProbabilityMeasure (selectModel φPrev f))
    (hselDP : ∀ φPrev, IsAlphaDPOn D α εSel (selectModel φPrev))
    (hsens : HasOpfPopulationSensitivityOn D pop α cBar)
    {post : TcoPost e m} (hpost : TcoPostMeasurable post) :
    ∀ T : ℕ, IsAlphaDPOn D α (ε₁ + (T : ℝ) * (εSel + ε₂))
      (fun f ↦ tcoIterMeasureWith selectModel pop α cBar ε₁ ε₂ post f T)
  | 0 => by
    rw [show ε₁ + ((0 : ℕ) : ℝ) * (εSel + ε₂) = ε₁ by ring]
    exact (isAlphaDPOn_tcoInitMeasure D hα hε₁).map measurable_init_state
  | t + 1 => by
    have ih := isAlphaDPOn_tcoIterMeasureWith hα hcBar hε₁ hε₂ hselMeas hselProb hselDP hsens
      hpost t
    have hbind := ih.bind
      (fun f _ ↦ measurable_tcoStepKernelWith hselMeas pop hα hcBar hε₂ (hpost t) f)
      (fun f _ s ↦ isProbabilityMeasure_tcoStepKernelWith hselProb pop hα hcBar hε₂ (hpost t) f s)
      (fun s ↦ isAlphaDPOn_tcoStepKernelWith hα hcBar hε₂ hselDP hsens (hpost t) s)
    rwa [show (ε₁ + (t : ℝ) * (εSel + ε₂)) + (εSel + ε₂) =
      ε₁ + ((t + 1 : ℕ) : ℝ) * (εSel + ε₂) by push_cast; ring] at hbind

/-- Unified privacy guarantee for `tcoMechanismWith`. -/
theorem isAlphaDPOn_tcoMechanismWith {D : Set (Fin e → ℝ)}
    {selectModel : (Fin e → ℝ) → (Fin e → ℝ) → Measure (Fin m)}
    {pop : Fin m → DcOpfModel n e} {α cBar ε₁ εSel ε₂ : ℝ} (hα : 0 < α) (hcBar : 0 < cBar)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hselMeas : ∀ f, Measurable (fun φPrev ↦ selectModel φPrev f))
    (hselProb : ∀ φPrev f, IsProbabilityMeasure (selectModel φPrev f))
    (hselDP : ∀ φPrev, IsAlphaDPOn D α εSel (selectModel φPrev))
    (hsens : HasOpfPopulationSensitivityOn D pop α cBar)
    {post : TcoPost e m} (hpost : TcoPostMeasurable post) (T : ℕ) :
    IsAlphaDPOn D α (ε₁ + (T : ℝ) * (εSel + ε₂))
      (tcoMechanismWith selectModel pop α cBar ε₁ ε₂ post T) :=
  (isAlphaDPOn_tcoIterMeasureWith hα hcBar hε₁ hε₂ hselMeas hselProb hselDP hsens hpost T).map
    measurable_fst

/-- Full $T$-iteration TCO mechanism with exponential-mechanism Step 2. -/
noncomputable def tcoMechanism [NeZero m] (pop : Fin m → DcOpfModel n e) (ψ α cBar ε₁ ε₂ : ℝ)
    (post : TcoPost e m) (T : ℕ) (f : Fin e → ℝ) : Measure (Fin e → ℝ) :=
  tcoMechanismWith (tcoSelectModelExpMeasure pop ψ α cBar ε₂) pop α cBar ε₁ ε₂ post T f

/-- Cumulative privacy of `tcoMechanism`: $(\varepsilon_1 + 2 T \varepsilon_2)$-DP on $D$. -/
theorem isAlphaDPOn_tcoMechanism [NeZero m] {D : Set (Fin e → ℝ)}
    {pop : Fin m → DcOpfModel n e} {ψ α cBar ε₁ ε₂ : ℝ} (hψ : 0 ≤ ψ) (hα : 0 < α)
    (hcBar : 0 < cBar) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hsens : HasOpfPopulationSensitivityOn D pop α cBar)
    {post : TcoPost e m} (hpost : TcoPostMeasurable post) (T : ℕ) :
    IsAlphaDPOn D α (ε₁ + 2 * (T : ℝ) * ε₂) (tcoMechanism pop ψ α cBar ε₁ ε₂ post T) := by
  have h := isAlphaDPOn_tcoMechanismWith hα hcBar hε₁ hε₂
    (fun f ↦ measurable_tcoSelectModelExpMeasure pop hψ α cBar ε₂ f)
    (fun φPrev f ↦ isProbabilityMeasure_tcoSelectModelExpMeasure pop ψ α cBar ε₂ φPrev f)
    (fun φPrev ↦ isAlphaDPOn_tcoSelectModelExpMeasure hα hcBar hε₂.le hsens φPrev) hsens hpost T
  rwa [show ε₁ + (T : ℝ) * (ε₂ + ε₂) = ε₁ + 2 * (T : ℝ) * ε₂ by ring] at h

/-- Budget-split $\varepsilon$-DP of `tcoMechanism` ($\varepsilon_1 = \varepsilon / 2$,
$\varepsilon_2 = \varepsilon / (4 T)$). -/
theorem isAlphaDPOn_tcoMechanism_of_split [NeZero m] {D : Set (Fin e → ℝ)}
    {pop : Fin m → DcOpfModel n e} {ψ α cBar ε : ℝ} {T : ℕ} (hT : 1 ≤ T) (hε : 0 < ε)
    (hψ : 0 ≤ ψ) (hα : 0 < α) (hcBar : 0 < cBar)
    (hsens : HasOpfPopulationSensitivityOn D pop α cBar)
    {post : TcoPost e m} (hpost : TcoPostMeasurable post) :
    IsAlphaDPOn D α ε (tcoMechanism pop ψ α cBar (ε / 2) (ε / (4 * (T : ℝ))) post T) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hdp := isAlphaDPOn_tcoMechanism hψ hα hcBar (half_pos hε)
    (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 4) hTpos)) hsens hpost T
  rwa [show ε / 2 + 2 * (T : ℝ) * (ε / (4 * (T : ℝ))) = ε by
    have hTne : (T : ℝ) ≠ 0 := hTpos.ne'; field_simp; ring] at hdp

/-- Global $\varepsilon$-DP specialization of `tcoMechanism` under budget splitting. -/
theorem isAlphaDP_tcoMechanism [NeZero m] {pop : Fin m → DcOpfModel n e} {ψ α cBar ε : ℝ}
    {T : ℕ} (hT : 1 ≤ T) (hε : 0 < ε) (hψ : 0 ≤ ψ) (hα : 0 < α) (hcBar : 0 < cBar)
    (hsens : HasOpfPopulationSensitivity pop α cBar)
    {post : TcoPost e m} (hpost : TcoPostMeasurable post) :
    IsAlphaDP α ε (tcoMechanism pop ψ α cBar (ε / 2) (ε / (4 * (T : ℝ))) post T) :=
  isAlphaDP_iff_isAlphaDPOn_univ.mpr (isAlphaDPOn_tcoMechanism_of_split hT hε hψ hα hcBar
    (hsens.hasOpfPopulationSensitivityOn Set.univ) hpost)

/-- Full $T$-iteration TCO mechanism with repaired Report-Noisy-Max Step 2. -/
noncomputable def tcoMechanismRnm [NeZero m] (pop : Fin m → DcOpfModel n e) (ψ α cBar ε₁ ε₂ : ℝ)
    (post : TcoPost e m) (T : ℕ) (f : Fin e → ℝ) : Measure (Fin e → ℝ) :=
  tcoMechanismWith (tcoSelectModelRnmMeasure pop ψ α cBar ε₂) pop α cBar ε₁ ε₂ post T f

/-- Cumulative privacy of `tcoMechanismRnm`: $(\varepsilon_1 + 2 T \varepsilon_2)$-DP on $D$. -/
theorem isAlphaDPOn_tcoMechanismRnm [NeZero m] {D : Set (Fin e → ℝ)}
    {pop : Fin m → DcOpfModel n e} {ψ α cBar ε₁ ε₂ : ℝ} (hψ : 0 ≤ ψ) (hα : 0 < α)
    (hcBar : 0 < cBar) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hsens : HasOpfPopulationSensitivityOn D pop α cBar)
    {post : TcoPost e m} (hpost : TcoPostMeasurable post) (T : ℕ) :
    IsAlphaDPOn D α (ε₁ + 2 * (T : ℝ) * ε₂) (tcoMechanismRnm pop ψ α cBar ε₁ ε₂ post T) := by
  have h := isAlphaDPOn_tcoMechanismWith hα hcBar hε₁ hε₂
    (fun f ↦ measurable_tcoSelectModelRnmMeasure pop hψ hα hcBar hε₂ f)
    (fun φPrev f ↦ isProbabilityMeasure_tcoSelectModelRnmMeasure pop ψ hα hcBar hε₂ φPrev f)
    (fun φPrev ↦ isAlphaDPOn_tcoSelectModelRnmMeasure hα hcBar hε₂ hsens φPrev) hsens hpost T
  rwa [show ε₁ + (T : ℝ) * (ε₂ + ε₂) = ε₁ + 2 * (T : ℝ) * ε₂ by ring] at h

/-- Budget-split $\varepsilon$-DP of `tcoMechanismRnm` ($\varepsilon_1 = \varepsilon / 2$,
$\varepsilon_2 = \varepsilon / (4 T)$). -/
theorem isAlphaDPOn_tcoMechanismRnm_of_split [NeZero m] {D : Set (Fin e → ℝ)}
    {pop : Fin m → DcOpfModel n e} {ψ α cBar ε : ℝ} {T : ℕ} (hT : 1 ≤ T) (hε : 0 < ε)
    (hψ : 0 ≤ ψ) (hα : 0 < α) (hcBar : 0 < cBar)
    (hsens : HasOpfPopulationSensitivityOn D pop α cBar)
    {post : TcoPost e m} (hpost : TcoPostMeasurable post) :
    IsAlphaDPOn D α ε (tcoMechanismRnm pop ψ α cBar (ε / 2) (ε / (4 * (T : ℝ))) post T) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hdp := isAlphaDPOn_tcoMechanismRnm hψ hα hcBar (half_pos hε)
    (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 4) hTpos)) hsens hpost T
  rwa [show ε / 2 + 2 * (T : ℝ) * (ε / (4 * (T : ℝ))) = ε by
    have hTne : (T : ℝ) ≠ 0 := hTpos.ne'; field_simp; ring] at hdp

/-- Full $T$-iteration TCO mechanism with literal Report-Noisy-Max Step 2. -/
noncomputable def tcoMechanismLiteralRnm [NeZero m] (pop : Fin m → DcOpfModel n e)
    (ψ α cBar ε₁ ε₂ : ℝ) (post : TcoPost e m) (T : ℕ) (f : Fin e → ℝ) : Measure (Fin e → ℝ) :=
  tcoMechanismWith (tcoSelectModelLiteralRnmMeasure pop ψ α cBar ε₂) pop α cBar ε₁ ε₂ post T f

/-- Cumulative privacy of `tcoMechanismLiteralRnm`:
$(\varepsilon_1 + 3 T \varepsilon_2)$-DP on $D$. -/
theorem isAlphaDPOn_tcoMechanismLiteralRnm [NeZero m] {D : Set (Fin e → ℝ)}
    {pop : Fin m → DcOpfModel n e} {ψ α cBar ε₁ ε₂ : ℝ} (hψ : 0 ≤ ψ) (hα : 0 < α)
    (hcBar : 0 < cBar) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hsens : HasOpfPopulationSensitivityOn D pop α cBar)
    {post : TcoPost e m} (hpost : TcoPostMeasurable post) (T : ℕ) :
    IsAlphaDPOn D α (ε₁ + 3 * (T : ℝ) * ε₂)
      (tcoMechanismLiteralRnm pop ψ α cBar ε₁ ε₂ post T) := by
  have h := isAlphaDPOn_tcoMechanismWith hα hcBar hε₁ hε₂
    (fun f ↦ measurable_tcoSelectModelLiteralRnmMeasure pop hψ hα hcBar hε₂ f)
    (fun φPrev f ↦ isProbabilityMeasure_tcoSelectModelLiteralRnmMeasure pop ψ hα hcBar hε₂ φPrev f)
    (fun φPrev ↦ isAlphaDPOn_tcoSelectModelLiteralRnmMeasure hα hcBar hε₂ hsens φPrev) hsens
    hpost T
  rwa [show ε₁ + (T : ℝ) * (2 * ε₂ + ε₂) = ε₁ + 3 * (T : ℝ) * ε₂ by ring] at h

/-- Budget-split $\varepsilon$-DP of `tcoMechanismLiteralRnm` ($\varepsilon_1 = \varepsilon / 2$,
$\varepsilon_2 = \varepsilon / (6 T)$). -/
theorem isAlphaDPOn_tcoMechanismLiteralRnm_of_split [NeZero m] {D : Set (Fin e → ℝ)}
    {pop : Fin m → DcOpfModel n e} {ψ α cBar ε : ℝ} {T : ℕ} (hT : 1 ≤ T) (hε : 0 < ε)
    (hψ : 0 ≤ ψ) (hα : 0 < α) (hcBar : 0 < cBar)
    (hsens : HasOpfPopulationSensitivityOn D pop α cBar)
    {post : TcoPost e m} (hpost : TcoPostMeasurable post) :
    IsAlphaDPOn D α ε
      (tcoMechanismLiteralRnm pop ψ α cBar (ε / 2) (ε / (6 * (T : ℝ))) post T) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hdp := isAlphaDPOn_tcoMechanismLiteralRnm hψ hα hcBar (half_pos hε)
    (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 6) hTpos)) hsens hpost T
  rwa [show ε / 2 + 3 * (T : ℝ) * (ε / (6 * (T : ℝ))) = ε by
    have hTne : (T : ℝ) ≠ 0 := hTpos.ne'; field_simp; ring] at hdp

/-! ### Laplace-only baseline comparison, single-model degeneracy, and sub-optimality -/

/-- Vector of Laplace-perturbed scores across all $m$ OPF models. -/
noncomputable def tcoNoisyScoreMeasure (pop : Fin m → DcOpfModel n e) (ψ α cBar ε₂ : ℝ)
    (φPrev f : Fin e → ℝ) : Measure (Fin m → ℝ) :=
  laplacePiMeasure (tcoScore pop ψ φPrev f) (cBar * α / ε₂)

/-- Releasing all $m$ Laplace-perturbed score values satisfies $(m\varepsilon_2)$-DP on $D$. -/
theorem isAlphaDPOn_tcoNoisyScoreMeasure [NeZero m] {D : Set (Fin e → ℝ)}
    {pop : Fin m → DcOpfModel n e} {ψ α cBar ε₂ : ℝ} (hα : 0 < α) (hcBar : 0 < cBar)
    (hε₂ : 0 < ε₂) (hsens : HasOpfPopulationSensitivityOn D pop α cBar) (φPrev : Fin e → ℝ) :
    IsAlphaDPOn D α ((m : ℝ) * ε₂) (tcoNoisyScoreMeasure pop ψ α cBar ε₂ φPrev) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hdp := isAlphaDPOn_laplacePiMeasure (D := D) (Q := tcoScore pop ψ φPrev)
    (mul_pos hm_pos (mul_pos hcBar hα)) (mul_pos hm_pos hε₂) (fun f f' h₁ h₂ hAdj ↦ by
      calc ∑ i : Fin m, |tcoScore pop ψ φPrev f i - tcoScore pop ψ φPrev f' i|
          ≤ ∑ _i : Fin m, (cBar * α) :=
            Finset.sum_le_sum fun i _ ↦ abs_tcoScore_sub_le hsens ψ φPrev h₁ h₂ hAdj i
        _ = (m : ℝ) * (cBar * α) := by simp [Finset.sum_const, nsmul_eq_mul])
  have hscale : ((m : ℝ) * (cBar * α)) / ((m : ℝ) * ε₂) = cBar * α / ε₂ :=
    mul_div_mul_left (cBar * α) ε₂ hm_pos.ne'
  simpa [tcoNoisyScoreMeasure, hscale] using hdp

/-- Privacy-loss comparison: for $m \ge 2$ and $\varepsilon_2 \ge 0$,
$2 T \varepsilon_2 \le m T \varepsilon_2$. -/
theorem two_mul_le_mul_of_two_le {m T : ℕ} {ε₂ : ℝ} (hm : 2 ≤ m) (hε₂ : 0 ≤ ε₂) :
    2 * (T : ℝ) * ε₂ ≤ (m : ℝ) * (T : ℝ) * ε₂ :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Nat.cast_nonneg T)) hε₂

/-- Strict privacy-loss reduction: for $m > 2$, $T \ge 1$, and $\varepsilon_2 > 0$,
$2 T \varepsilon_2 < m T \varepsilon_2$. -/
theorem two_mul_lt_mul_of_two_lt {m T : ℕ} {ε₂ : ℝ} (hm : 2 < m) (hT : 1 ≤ T) (hε₂ : 0 < ε₂) :
    2 * (T : ℝ) * ε₂ < (m : ℝ) * (T : ℝ) * ε₂ :=
  mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast hm)
      (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT))) hε₂

/-- Strict privacy-loss reduction for literal RNM: for $m > 3$, $T \ge 1$, and $\varepsilon_2 > 0$,
$3 T \varepsilon_2 < m T \varepsilon_2$. -/
theorem three_mul_lt_mul_of_three_lt {m T : ℕ} {ε₂ : ℝ} (hm : 3 < m) (hT : 1 ≤ T) (hε₂ : 0 < ε₂) :
    3 * (T : ℝ) * ε₂ < (m : ℝ) * (T : ℝ) * ε₂ :=
  mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast hm)
      (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT))) hε₂

private lemma eq_dirac_zero_of_isProbabilityMeasure_fin_one {μ : Measure (Fin 1)}
    [IsProbabilityMeasure μ] : μ = Measure.dirac 0 := by
  ext E _
  by_cases h0 : (0 : Fin 1) ∈ E
  · have hEq : E = Set.univ := by ext i; simp [Subsingleton.elim i 0, h0]
    rw [hEq, measure_univ, Measure.dirac_apply' 0 MeasurableSet.univ, Set.indicator_of_mem trivial,
      Pi.one_apply]
  · have hEq : E = ∅ := by ext i; simp [Subsingleton.elim i 0, h0]
    rw [hEq, measure_empty, measure_empty]

/-- Single-model degeneracy: when $m = 1$, `tcoSelectModelExpMeasure` equals `Measure.dirac 0`. -/
theorem tcoSelectModelExpMeasure_eq_dirac_of_one (pop : Fin 1 → DcOpfModel n e)
    (ψ α cBar ε₂ : ℝ) (φPrev f : Fin e → ℝ) :
    tcoSelectModelExpMeasure pop ψ α cBar ε₂ φPrev f = Measure.dirac 0 := by
  have _ : IsProbabilityMeasure (tcoSelectModelExpMeasure pop ψ α cBar ε₂ φPrev f) :=
    isProbabilityMeasure_tcoSelectModelExpMeasure pop ψ α cBar ε₂ φPrev f
  exact eq_dirac_zero_of_isProbabilityMeasure_fin_one

/-- Single-model degeneracy: when $m = 1$, `tcoSelectModelRnmMeasure` equals `Measure.dirac 0`. -/
theorem tcoSelectModelRnmMeasure_eq_dirac_of_one (pop : Fin 1 → DcOpfModel n e) (ψ : ℝ)
    {α cBar ε₂ : ℝ} (hα : 0 < α) (hcBar : 0 < cBar) (hε₂ : 0 < ε₂) (φPrev f : Fin e → ℝ) :
    tcoSelectModelRnmMeasure pop ψ α cBar ε₂ φPrev f = Measure.dirac 0 := by
  have _ : IsProbabilityMeasure (tcoSelectModelRnmMeasure pop ψ α cBar ε₂ φPrev f) :=
    isProbabilityMeasure_tcoSelectModelRnmMeasure pop ψ hα hcBar hε₂ φPrev f
  exact eq_dirac_zero_of_isProbabilityMeasure_fin_one

/-- Mean percentage relative sub-optimality $\Delta \mathcal{C}$ of a synthetic capacity vector
$\varphi$ across an $m$-model DC-OPF population. -/
noncomputable def meanRelativeSuboptimality (pop : Fin m → DcOpfModel n e) (ψ : ℝ)
    (f φ : Fin e → ℝ) : ℝ :=
  (m : ℝ)⁻¹ *
    (∑ i : Fin m, |dcOpfCost (pop i) f - relaxedDcOpfCost (pop i) ψ φ| / dcOpfCost (pop i) f) * 100

/-- Nonnegativity of `meanRelativeSuboptimality` when all baseline OPF costs are nonnegative. -/
theorem meanRelativeSuboptimality_nonneg {pop : Fin m → DcOpfModel n e} (ψ : ℝ)
    {f : Fin e → ℝ} (hcost : ∀ i : Fin m, 0 ≤ dcOpfCost (pop i) f) (φ : Fin e → ℝ) :
    0 ≤ meanRelativeSuboptimality pop ψ f φ := by
  rw [meanRelativeSuboptimality]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (hcost i))) (by norm_num)

/-- Vanishing of `meanRelativeSuboptimality` when relaxed and baseline costs match. -/
theorem meanRelativeSuboptimality_eq_zero_of_cost_eq {pop : Fin m → DcOpfModel n e} {ψ : ℝ}
    {f φ : Fin e → ℝ} (hEq : ∀ i : Fin m, relaxedDcOpfCost (pop i) ψ φ = dcOpfCost (pop i) f) :
    meanRelativeSuboptimality pop ψ f φ = 0 := by
  simp [meanRelativeSuboptimality, hEq]

end Papers.arxiv_2303_11079
