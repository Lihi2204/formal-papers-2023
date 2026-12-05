module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ivkovic, Serap Oztop, Seyyed
   Mohammad Tabatabaie, "Dynamical properties and some classes of non-porous subsets",
   arXiv:2301.02908, https://arxiv.org/abs/2301.02908, DOI: https://doi.org/10.11650/tjm/231204.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_02908/README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Papers.arxiv_2301_02908.LebesgueSpaces
public import Papers.arxiv_2301_02908.Porosity

/-!
# Weighted Composition Operators on $L^\infty(\Omega, \mu)$ and Non-$\sigma$-Porosity

This module formalizes the weighted composition operator $T_{\alpha, w, \infty}$ on
$L^\infty(\Omega, \mu)$ and the non-$\sigma$-porosity theorems for its iterates and
non-hypercyclic vectors from the second half of Section 3 (lines 551–621) of Ivković, Öztop,
and Tabatabaie, *Dynamical Properties and Some Classes of Non-porous Subsets of Lebesgue Spaces*
(`arXiv:2301.02908v1`).

## Main declarations

* `Papers.arxiv_2301_02908.weightedCompositionLinfty`: the weighted composition continuous linear
  operator $T_{\alpha, w, \infty} : L^\infty(\Omega, \mu) \to L^\infty(\Omega, \mu)$ mapping $f$ to
  $w \cdot (f \circ \alpha)$.
* `Papers.arxiv_2301_02908.compBackwardWeightProd`,
  `Papers.arxiv_2301_02908.compForwardWeightProd`: the backward- and forward-iterated weight
  products $\prod_{k=1}^m (w \circ \alpha^{-k})$ and $\prod_{k=1}^m (w \circ \alpha^{m-k})$.
* `Papers.arxiv_2301_02908.coeFn_weightedCompositionLinfty_pow`,
  `Papers.arxiv_2301_02908.eLpNorm_weightedCompositionLinfty_pow`,
  `Papers.arxiv_2301_02908.eLpNorm_weightedCompositionLinfty_pow_sub_indicator`: the $m$-th
  iterate a.e. formula and essential-supremum norm invariance identities (lines 565–566 and
  599–601).
* `Papers.arxiv_2301_02908.compLowerBoundFn`: the lower-bound envelope function $j_{\alpha, w}$
  of Theorem 3.13.
* `Papers.arxiv_2301_02908.not_isSigmaPorous_weightedCompositionLinfty_norm_ge_one`,
  `Papers.arxiv_2301_02908.not_isSigmaPorous_nonHypercyclicVectors_weightedCompositionLinfty`:
  Theorem 3.13.
* `Papers.arxiv_2301_02908.mulLeftMeasurableEquiv`,
  `Papers.arxiv_2301_02908.groupWeightedTranslationLinfty`,
  `not_isSigmaPorous_nonHypercyclicVectors_groupWeightedTranslationLinfty`:
  Corollary 3.14.
* `Papers.arxiv_2301_02908.intWeightedTranslationLinfty`,
  `Papers.arxiv_2301_02908.not_isSigmaPorous_nonHypercyclicVectors_intWeightedTranslationLinfty`:
  Corollary 3.15.
* `Papers.arxiv_2301_02908.not_isSigmaPorous_weightedCompositionLinfty_sub_indicator`:
  Theorem 3.16.
* `Papers.arxiv_2301_02908.realSubOneMeasurableEquiv`,
  `Papers.arxiv_2301_02908.example_3_17_volume_pos`,
  `Papers.arxiv_2301_02908.example_3_17_volume_lt_top`,
  `Papers.arxiv_2301_02908.example_3_17_disjoint`,
  `Papers.arxiv_2301_02908.example_3_17_exists_lower_bound`: Example 3.17.
* `Papers.arxiv_2301_02908.not_isSigmaPorous_weightedCompositionLinfty_of_inf_pos`,
  `not_isSigmaPorous_nonHypercyclicVectors_single_weightedCompositionLinfty`:
  Theorem 3.18.

## Source correspondence

* `main.tex`:
  * Weighted composition operator $T_{\alpha, w, \infty}$ (lines 551–555).
  * Theorem 3.13 (lines 556–572).
  * Corollary 3.14 (lines 574–578).
  * Corollary 3.15 (lines 580–584).
  * Theorem 3.16 (`\label{317}`, lines 586–607).
  * Example 3.17 (lines 609–611).
  * Theorem 3.18 (lines 615–620).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_02908

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Essential-supremum norm invariance under bimeasurable quasi-measure-preserving maps -/

section NormInvariance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Composing a function with a quasi-measure-preserving measurable embedding does not increase its
essential supremum seminorm. -/
theorem eLpNormEssSup_comp_le_of_quasiMeasurePreserving {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {μ : Measure Ω} {f : Ω → Ω} (hf_emb : MeasurableEmbedding f)
    (hf : QuasiMeasurePreserving f μ μ) (g : Ω → ε) :
    eLpNormEssSup (g ∘ f) μ ≤ eLpNormEssSup g μ := by
  rw [← hf_emb.eLpNormEssSup_map_measure]
  exact eLpNormEssSup_mono_measure g hf.absolutelyContinuous

/-- If `α : Ω ≃ᵐ Ω` and `α.symm` are both quasi-measure-preserving with respect to `μ`, then
composing with `α` preserves `eLpNormEssSup`. -/
theorem eLpNormEssSup_comp_measurableEquiv {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : Measure Ω} (α : Ω ≃ᵐ Ω) (hα : QuasiMeasurePreserving α μ μ)
    (hα_symm : QuasiMeasurePreserving α.symm μ μ) (g : Ω → ε) :
    eLpNormEssSup (g ∘ α) μ = eLpNormEssSup g μ := by
  refine le_antisymm (eLpNormEssSup_comp_le_of_quasiMeasurePreserving α.measurableEmbedding hα g) ?_
  have hcomp : (g ∘ α) ∘ α.symm = g := by
    ext x
    simp
  calc
    eLpNormEssSup g μ = eLpNormEssSup ((g ∘ α) ∘ α.symm) μ := by rw [hcomp]
    _ ≤ eLpNormEssSup (g ∘ α) μ :=
      eLpNormEssSup_comp_le_of_quasiMeasurePreserving α.symm.measurableEmbedding hα_symm (g ∘ α)

/-- If `α : Ω ≃ᵐ Ω` and `α.symm` are both quasi-measure-preserving with respect to `μ`, then
composing with `α` preserves `eLpNorm · ⊤ μ`. -/
theorem eLpNorm_top_comp_measurableEquiv {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} (α : Ω ≃ᵐ Ω) (hα : QuasiMeasurePreserving α μ μ)
    (hα_symm : QuasiMeasurePreserving α.symm μ μ) (g : Ω → E) :
    eLpNorm (g ∘ α) ⊤ μ = eLpNorm g ⊤ μ := by
  by_cases hg : AEStronglyMeasurable g μ
  · have hgα : AEStronglyMeasurable (g ∘ α) μ := hg.comp_quasiMeasurePreserving hα
    rw [eLpNorm_exponent_top hgα, eLpNorm_exponent_top hg]
    exact eLpNormEssSup_comp_measurableEquiv α hα hα_symm g
  · have hgα : ¬ AEStronglyMeasurable (g ∘ α) μ := by
      intro h
      apply hg
      have hcomp : (g ∘ α) ∘ α.symm = g := by
        ext x
        simp
      rw [← hcomp]
      exact h.comp_quasiMeasurePreserving hα_symm
    rw [eLpNorm_of_not_aestronglyMeasurable hgα, eLpNorm_of_not_aestronglyMeasurable hg]

/-- If `α : Ω ≃ᵐ Ω` and `α.symm` are both quasi-measure-preserving with respect to `μ`, then
composing with `α.symm` preserves `eLpNorm · ⊤ μ`. -/
theorem eLpNorm_top_comp_measurableEquiv_symm {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} (α : Ω ≃ᵐ Ω) (hα : QuasiMeasurePreserving α μ μ)
    (hα_symm : QuasiMeasurePreserving α.symm μ μ) (g : Ω → E) :
    eLpNorm (g ∘ α.symm) ⊤ μ = eLpNorm g ⊤ μ :=
  eLpNorm_top_comp_measurableEquiv α.symm hα_symm hα g

/-- Iterated composition with `α` preserves `eLpNorm · ⊤ μ`. -/
theorem eLpNorm_top_comp_iterate {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} (α : Ω ≃ᵐ Ω) (hα : QuasiMeasurePreserving α μ μ)
    (hα_symm : QuasiMeasurePreserving α.symm μ μ) (m : ℕ) (g : Ω → E) :
    eLpNorm (g ∘ (α^[m])) ⊤ μ = eLpNorm g ⊤ μ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ, ← Function.comp_assoc,
      eLpNorm_top_comp_measurableEquiv α hα hα_symm (g ∘ (α^[m])), ih]

/-- Iterated composition with `α.symm` preserves `eLpNorm · ⊤ μ`. -/
theorem eLpNorm_top_comp_symm_iterate {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} (α : Ω ≃ᵐ Ω) (hα : QuasiMeasurePreserving α μ μ)
    (hα_symm : QuasiMeasurePreserving α.symm μ μ) (m : ℕ) (g : Ω → E) :
    eLpNorm (g ∘ (α.symm^[m])) ⊤ μ = eLpNorm g ⊤ μ :=
  eLpNorm_top_comp_iterate α.symm hα_symm hα m g

/-- Lower-bound criterion for `eLpNorm · ⊤ μ`: if `‖g x‖ ≥ 1` almost everywhere on a set `s` of
nonzero measure, then `1 ≤ eLpNorm g ⊤ μ`. -/
theorem one_le_eLpNorm_top_of_ae_on_set {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} {g : Ω → E} (hg : AEStronglyMeasurable g μ) {s : Set Ω} (hs : μ s ≠ 0)
    (h : ∀ᵐ x ∂μ, x ∈ s → (1 : ℝ) ≤ ‖g x‖) :
    (1 : ℝ≥0∞) ≤ eLpNorm g ⊤ μ := by
  rw [eLpNorm_exponent_top hg]
  by_contra! hlt
  have hae : ∀ᵐ x ∂μ, x ∉ s := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup g μ, h] with x hle hx hxs
    have h1 : (1 : ℝ≥0∞) ≤ ‖g x‖ₑ := by
      rw [← ENNReal.ofReal_one, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hx hxs)
    exact not_lt_of_ge (h1.trans hle) hlt
  have hnull : μ {a | ¬ a ∉ s} = 0 := ae_iff.mp hae
  simp only [not_not, Set.ofPred_mem_eq] at hnull
  exact hs hnull

end NormInvariance

/-! ### Section 1: Weighted Composition Operator $T_{\alpha, w, \infty}$ -/

section WeightedCompositionOperator

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Pointwise action `x ↦ (w x : ℂ) * f (α x)` preserves membership in $L^\infty(\Omega, \mu)$. -/
theorem memLp_weightedCompositionLinfty (μ : Measure Ω) (α : Ω ≃ᵐ Ω)
    (hα : QuasiMeasurePreserving α μ μ) (hα_symm : QuasiMeasurePreserving α.symm μ μ)
    (w : Ω → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M) (f : Lp ℂ ⊤ μ) :
    MemLp (fun x ↦ (w x : ℂ) * f (α x)) ⊤ μ := by
  have hfα_meas : AEStronglyMeasurable (f ∘ α) μ :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hα
  have hfα_lp : MemLp (f ∘ α) ⊤ μ := by
    rw [memLp_iff, eLpNorm_top_comp_measurableEquiv α hα hα_symm]
    exact Lp.eLpNorm_lt_top f
  have hw_c : AEStronglyMeasurable (fun x ↦ (w x : ℂ)) μ :=
    (Complex.continuous_ofReal.measurable.comp hw_meas).aestronglyMeasurable
  refine MemLp.of_le_mul hfα_lp (c := hw_bdd.choose) (hw_c.mul hfα_meas) ?_
  refine Eventually.of_forall fun x ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos x).le]
  exact mul_le_mul_of_nonneg_right (hw_bdd.choose_spec x) (norm_nonneg _)

/-- The weighted composition operator $T_{\alpha, w, \infty}$ on $L^\infty(\Omega, \mu)$
(lines 551–555), mapping $f \in L^\infty(\Omega, \mu)$ to $x \mapsto w(x) f(\alpha(x))$. -/
noncomputable def weightedCompositionLinfty (μ : Measure Ω) (α : Ω ≃ᵐ Ω)
    (hα : QuasiMeasurePreserving α μ μ) (hα_symm : QuasiMeasurePreserving α.symm μ μ)
    (w : Ω → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M) :
    Lp ℂ ⊤ μ →L[ℂ] Lp ℂ ⊤ μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd f).toLp
          (fun x ↦ (w x : ℂ) * f (α x))
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hα.ae_eq_comp (Lp.coeFn_add f g)] with x hx
        dsimp only [Pi.add_apply, Function.comp_apply] at hx ⊢
        rw [hx, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hα.ae_eq_comp (Lp.coeFn_smul c f)] with x hx
        dsimp only [Pi.smul_apply, Function.comp_apply] at hx ⊢
        rw [hx, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    hw_bdd.choose fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      by_cases hM : 0 ≤ hw_bdd.choose
      · have hle : eLpNorm (fun x ↦ (w x : ℂ) * f (α x)) ⊤ μ ≤
            ENNReal.ofReal hw_bdd.choose * eLpNorm (f ∘ α) ⊤ μ := by
          calc
            eLpNorm (fun x ↦ (w x : ℂ) * f (α x)) ⊤ μ ≤
                eLpNorm (fun x ↦ (hw_bdd.choose : ℂ) * f (α x)) ⊤ μ := by
              refine eLpNorm_mono_ae ((Complex.continuous_ofReal.measurable.comp
                hw_meas).aestronglyMeasurable.mul
                  ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hα))
                (Eventually.of_forall fun x ↦ ?_)
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (hw_pos x).le, Real.norm_of_nonneg hM]
              exact mul_le_mul_of_nonneg_right (hw_bdd.choose_spec x) (norm_nonneg _)
            _ = ENNReal.ofReal hw_bdd.choose * eLpNorm (f ∘ α) ⊤ μ := by
              have hsmul : eLpNorm ((hw_bdd.choose : ℂ) • (f ∘ α)) ⊤ μ =
                  ‖(hw_bdd.choose : ℂ)‖ₑ * eLpNorm (f ∘ α) ⊤ μ :=
                eLpNorm_const_smul (hw_bdd.choose : ℂ) (f ∘ α) ⊤ μ
              rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hM] at hsmul
              exact hsmul
        rw [eLpNorm_top_comp_measurableEquiv α hα hα_symm] at hle
        have htop : ENNReal.ofReal hw_bdd.choose * eLpNorm f ⊤ μ ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
        have htr := ENNReal.toReal_mono htop hle
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at htr
      · have hEmpty : IsEmpty Ω := ⟨fun x ↦ hM ((hw_pos x).le.trans (hw_bdd.choose_spec x))⟩
        simp [eLpNorm_of_isEmpty]

/-- `weightedCompositionLinfty` acts pointwise almost everywhere as `x ↦ (w x : ℂ) * f (α x)`. -/
theorem coeFn_weightedCompositionLinfty (μ : Measure Ω) (α : Ω ≃ᵐ Ω)
    (hα : QuasiMeasurePreserving α μ μ) (hα_symm : QuasiMeasurePreserving α.symm μ μ)
    (w : Ω → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M) (f : Lp ℂ ⊤ μ) :
    weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd f =ᵐ[μ]
      fun x ↦ (w x : ℂ) * f (α x) :=
  (memLp_weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd f).coeFn_toLp

/-- The backward-iterated weight product
$\prod_{k=1}^m (w \circ \alpha^{-k})(x)$ from Theorem 3.13 (line 558) and Theorem 3.16
(line 591). -/
def compBackwardWeightProd (α : Ω ≃ᵐ Ω) (w : Ω → ℝ) (m : ℕ) (x : Ω) : ℝ :=
  ∏ k ∈ Finset.Icc 1 m, w ((α.symm^[k]) x)

/-- The forward-iterated weight product
$\prod_{k=1}^m (w \circ \alpha^{m-k})(x)$ from lines 565 and 599. -/
def compForwardWeightProd (α : Ω ≃ᵐ Ω) (w : Ω → ℝ) (m : ℕ) (x : Ω) : ℝ :=
  ∏ k ∈ Finset.Icc 1 m, w ((α^[m - k]) x)

@[simp]
theorem compBackwardWeightProd_zero (α : Ω ≃ᵐ Ω) (w : Ω → ℝ) (x : Ω) :
    compBackwardWeightProd α w 0 x = 1 := by
  simp [compBackwardWeightProd]

@[simp]
theorem compForwardWeightProd_zero (α : Ω ≃ᵐ Ω) (w : Ω → ℝ) (x : Ω) :
    compForwardWeightProd α w 0 x = 1 := by
  simp [compForwardWeightProd]

/-- If `w` is everywhere positive, then `compBackwardWeightProd α w m x > 0`. -/
theorem compBackwardWeightProd_pos (α : Ω ≃ᵐ Ω) {w : Ω → ℝ} (hw_pos : ∀ x, 0 < w x)
    (m : ℕ) (x : Ω) :
    0 < compBackwardWeightProd α w m x :=
  Finset.prod_pos fun k _ ↦ hw_pos ((α.symm^[k]) x)

/-- If `w` is everywhere positive, then `compForwardWeightProd α w m x > 0`. -/
theorem compForwardWeightProd_pos (α : Ω ≃ᵐ Ω) {w : Ω → ℝ} (hw_pos : ∀ x, 0 < w x)
    (m : ℕ) (x : Ω) :
    0 < compForwardWeightProd α w m x :=
  Finset.prod_pos fun k _ ↦ hw_pos ((α^[m - k]) x)

/-- Measurability of `compBackwardWeightProd α w m`. -/
theorem measurable_compBackwardWeightProd (α : Ω ≃ᵐ Ω) {w : Ω → ℝ} (hw_meas : Measurable w)
    (m : ℕ) :
    Measurable (compBackwardWeightProd α w m) := by
  unfold compBackwardWeightProd
  refine Finset.measurable_prod _ fun k _ ↦ ?_
  exact hw_meas.comp (α.symm.measurable.iterate k)

/-- Measurability of `compForwardWeightProd α w m`. -/
theorem measurable_compForwardWeightProd (α : Ω ≃ᵐ Ω) {w : Ω → ℝ} (hw_meas : Measurable w)
    (m : ℕ) :
    Measurable (compForwardWeightProd α w m) := by
  unfold compForwardWeightProd
  refine Finset.measurable_prod _ fun k _ ↦ ?_
  exact hw_meas.comp (α.measurable.iterate (m - k))

/-- Step relation for `compForwardWeightProd`:
$\prod_{k=1}^{m+1} w(\alpha^{m+1-k}(x)) = w(x) \prod_{k=1}^m w(\alpha^{m-k}(\alpha(x)))$. -/
theorem compForwardWeightProd_succ (α : Ω ≃ᵐ Ω) (w : Ω → ℝ) (m : ℕ) (x : Ω) :
    compForwardWeightProd α w (m + 1) x = w x * compForwardWeightProd α w m (α x) := by
  unfold compForwardWeightProd
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.sub_self, Function.iterate_zero_apply,
    mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hle : k ≤ m := (Finset.mem_Icc.mp hk).2
  rw [Nat.succ_sub hle, Function.iterate_succ_apply]

/-- Iterates of `α` and `α.symm` cancel on the left: $(\alpha^m)(\alpha^{-m}(x)) = x$. -/
theorem iterate_apply_symm_iterate (α : Ω ≃ᵐ Ω) (m : ℕ) (x : Ω) :
    (α^[m]) ((α.symm^[m]) x) = x :=
  (α.right_inv.iterate m) x

/-- Iterates of `α.symm` and `α` cancel on the left: $(\alpha^{-m})(\alpha^m(x)) = x$. -/
theorem symm_iterate_apply_iterate (α : Ω ≃ᵐ Ω) (m : ℕ) (x : Ω) :
    (α.symm^[m]) ((α^[m]) x) = x :=
  (α.left_inv.iterate m) x

/-- Composing `compForwardWeightProd α w m` with `α.symm^[m]` yields
`compBackwardWeightProd α w m`. -/
theorem compForwardWeightProd_symm_iterate (α : Ω ≃ᵐ Ω) (w : Ω → ℝ) (m : ℕ) (x : Ω) :
    compForwardWeightProd α w m ((α.symm^[m]) x) = compBackwardWeightProd α w m x := by
  unfold compForwardWeightProd compBackwardWeightProd
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hle : k ≤ m := (Finset.mem_Icc.mp hk).2
  have hsplit : m = (m - k) + k := (Nat.sub_add_cancel hle).symm
  conv_lhs =>
    rw [hsplit, Function.iterate_add_apply, Nat.add_sub_cancel,
      iterate_apply_symm_iterate α (m - k)]

/-- Pointwise a.e. formula for the $m$-th iterate of `weightedCompositionLinfty`
(lines 565 and 599):
$(T_{\alpha, w, \infty}^m f)(x) = \prod_{k=1}^m w(\alpha^{m-k}(x)) f(\alpha^m(x))$ almost
everywhere. -/
theorem coeFn_weightedCompositionLinfty_pow (μ : Measure Ω) (α : Ω ≃ᵐ Ω)
    (hα : QuasiMeasurePreserving α μ μ) (hα_symm : QuasiMeasurePreserving α.symm μ μ)
    (w : Ω → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M) (m : ℕ) (f : Lp ℂ ⊤ μ) :
    ((weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd ^ m) f) =ᵐ[μ]
      fun x ↦ (compForwardWeightProd α w m x : ℂ) * f ((α^[m]) x) := by
  let T := weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd
  induction m with
  | zero =>
    filter_upwards with x
    simp
  | succ m ih =>
    have hpow : (T ^ (m + 1)) f = T ((T ^ m) f) := by
      rw [pow_succ']
      rfl
    rw [hpow]
    filter_upwards [coeFn_weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd
      ((T ^ m) f), hα.ae_eq_comp ih] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx2
    rw [hx1, hx2, compForwardWeightProd_succ, Function.iterate_succ_apply, Complex.ofReal_mul,
      mul_assoc]

/-- Essential-supremum norm invariance identity for $T_{\alpha, w, \infty}^m$ (lines 565–566):
$\|T_{\alpha, w, \infty}^m f\|_\infty = \|\prod_{k=1}^m (w \circ \alpha^{-k}) f\|_\infty$. -/
theorem eLpNorm_weightedCompositionLinfty_pow (μ : Measure Ω) (α : Ω ≃ᵐ Ω)
    (hα : QuasiMeasurePreserving α μ μ) (hα_symm : QuasiMeasurePreserving α.symm μ μ)
    (w : Ω → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M) (m : ℕ) (f : Lp ℂ ⊤ μ) :
    eLpNorm ((weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd ^ m) f) ⊤ μ =
      eLpNorm (fun x ↦ (compBackwardWeightProd α w m x : ℂ) * f x) ⊤ μ := by
  rw [eLpNorm_congr_ae (coeFn_weightedCompositionLinfty_pow μ α hα hα_symm w hw_meas hw_pos
    hw_bdd m f)]
  rw [← eLpNorm_top_comp_symm_iterate α hα hα_symm m]
  congr 1
  ext x
  dsimp only [Function.comp_apply]
  rw [compForwardWeightProd_symm_iterate, iterate_apply_symm_iterate]

/-- The indicator function $\chi_F \in L^\infty(\Omega, \mu)$ of a measurable set
$F \subseteq \Omega$. -/
noncomputable def linftyIndicator (μ : Measure Ω) (F : Set Ω) (hF : MeasurableSet F) :
    Lp ℂ ⊤ μ :=
  (memLp_top_of_bound (aestronglyMeasurable_const.indicator hF) 1
    (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ F <;> simp [hx])).toLp (F.indicator fun _ ↦ (1 : ℂ))

/-- `linftyIndicator μ F hF` coincides almost everywhere with `F.indicator (fun _ ↦ (1 : ℂ))`. -/
theorem coeFn_linftyIndicator (μ : Measure Ω) (F : Set Ω) (hF : MeasurableSet F) :
    linftyIndicator μ F hF =ᵐ[μ] F.indicator fun _ ↦ (1 : ℂ) :=
  MemLp.coeFn_toLp _

/-- Essential-supremum norm invariance identity with an indicator shift (lines 599–601):
for any measurable set $F$ and $\chi_F \in L^\infty(\Omega, \mu)$ representing $1_F$,
$\|T_{\alpha, w, \infty}^m f - \chi_F\|_\infty =
  \|\prod_{k=1}^m (w \circ \alpha^{-k}) f - 1_{\alpha^m(F)}\|_\infty$. -/
theorem eLpNorm_weightedCompositionLinfty_pow_sub_indicator (μ : Measure Ω) (α : Ω ≃ᵐ Ω)
    (hα : QuasiMeasurePreserving α μ μ) (hα_symm : QuasiMeasurePreserving α.symm μ μ)
    (w : Ω → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M) (m : ℕ) (f : Lp ℂ ⊤ μ)
    {F : Set Ω} {χ_F : Lp ℂ ⊤ μ} (hχ_F : χ_F =ᵐ[μ] F.indicator fun _ ↦ (1 : ℂ)) :
    eLpNorm ((weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd ^ m) f - χ_F) ⊤ μ =
      eLpNorm (fun x ↦ (compBackwardWeightProd α w m x : ℂ) * f x -
        ((α^[m]) '' F).indicator (fun _ ↦ (1 : ℂ)) x) ⊤ μ := by
  have hsub :
      ((weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd ^ m) f - χ_F :
        Lp ℂ ⊤ μ) =ᵐ[μ]
        fun y ↦ (compForwardWeightProd α w m y : ℂ) * f ((α^[m]) y) -
          F.indicator (fun _ ↦ (1 : ℂ)) y := by
    filter_upwards [Lp.coeFn_sub
      ((weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd ^ m) f) χ_F,
      coeFn_weightedCompositionLinfty_pow μ α hα hα_symm w hw_meas hw_pos hw_bdd m f, hχ_F]
      with y hy1 hy2 hy3
    rw [hy1, Pi.sub_apply, hy2, hy3]
  rw [eLpNorm_congr_ae hsub, ← eLpNorm_top_comp_symm_iterate α hα hα_symm m]
  congr 1
  ext x
  dsimp only [Function.comp_apply]
  rw [compForwardWeightProd_symm_iterate, iterate_apply_symm_iterate]
  congr 1
  have hmem : (α.symm^[m]) x ∈ F ↔ x ∈ (α^[m]) '' F := by
    constructor
    · intro hx
      exact ⟨(α.symm^[m]) x, hx, iterate_apply_symm_iterate α m x⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [symm_iterate_apply_iterate]
  by_cases hx : x ∈ (α^[m]) '' F
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mp hx)]

end WeightedCompositionOperator

/-! ### Section 2: Theorem 3.13 (lines 556–572) -/

section Theorem313

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The lower-bound envelope function
$j_{\alpha, w} := \sum_{n \in \mathbb{N}} (\prod_{k=1}^{\gamma_n}
  (w \circ \alpha^{-k}))^{-1} \chi_{A_n}$
from Theorem 3.13 (line 558), taking value $(\prod_{k=1}^{\gamma_n} w(\alpha^{-k}(x)))^{-1}$ on
each $A_n$ and $0$ outside $\bigcup_n A_n$. -/
noncomputable def compLowerBoundFn (α : Ω ≃ᵐ Ω) (w : Ω → ℝ) (γ : ℕ → ℕ) (A : ℕ → Set Ω)
    (x : Ω) : ℂ := by
  classical
  exact if h : ∃ n : ℕ, x ∈ A n then
    (((compBackwardWeightProd α w (γ (Nat.find h)) x)⁻¹ : ℝ) : ℂ)
  else
    0

/-- Value of `compLowerBoundFn α w γ A` on `A n` when the sets `A` are pairwise disjoint. -/
theorem compLowerBoundFn_of_mem (α : Ω ≃ᵐ Ω) (w : Ω → ℝ) (γ : ℕ → ℕ) {A : ℕ → Set Ω}
    (hA_disj : Pairwise (Disjoint on A)) {n : ℕ} {x : Ω} (hx : x ∈ A n) :
    compLowerBoundFn α w γ A x = (((compBackwardWeightProd α w (γ n) x)⁻¹ : ℝ) : ℂ) := by
  classical
  have hex : ∃ m : ℕ, x ∈ A m := ⟨n, hx⟩
  simp only [compLowerBoundFn, hex, ↓reduceDIte]
  have hfind : x ∈ A (Nat.find hex) := Nat.find_spec hex
  have heq : Nat.find hex = n :=
    by_contra fun hne ↦ Set.disjoint_left.mp (hA_disj hne) hfind hx
  rw [heq]

/-- Value of `compLowerBoundFn α w γ A` outside `⋃ n, A n`. -/
theorem compLowerBoundFn_of_notMem (α : Ω ≃ᵐ Ω) (w : Ω → ℝ) (γ : ℕ → ℕ) (A : ℕ → Set Ω)
    {x : Ω} (hx : x ∉ ⋃ n : ℕ, A n) :
    compLowerBoundFn α w γ A x = 0 := by
  classical
  have hnot : ¬ ∃ n : ℕ, x ∈ A n := by
    simpa [Set.mem_iUnion] using hx
  simp only [compLowerBoundFn, hnot, ↓reduceDIte]

/-- Norm lower bound from the proof of **Theorem 3.13** (lines 563–570): if $|f| \ge |j_{\alpha,w}|$
almost everywhere, then $\|T_{\alpha, w, \infty}^{\gamma_n} f\|_\infty \ge 1$ for every
$n \in \mathbb{N}$. -/
theorem one_le_norm_weightedCompositionLinfty_pow_of_ae_le (μ : Measure Ω) (α : Ω ≃ᵐ Ω)
    (hα : QuasiMeasurePreserving α μ μ) (hα_symm : QuasiMeasurePreserving α.symm μ μ)
    (w : Ω → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M) (γ : ℕ → ℕ) {A : ℕ → Set Ω}
    (hA_disj : Pairwise (Disjoint on A)) (hA_pos : ∀ n : ℕ, μ (A n) ≠ 0)
    {f : Lp ℂ ⊤ μ} (hf : ∀ᵐ x ∂μ, ‖compLowerBoundFn α w γ A x‖ ≤ ‖f x‖) (n : ℕ) :
    1 ≤ ‖(weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd ^ (γ n)) f‖ := by
  let T := weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd
  rw [Lp.norm_def]
  have h1 : (1 : ℝ≥0∞) ≤ eLpNorm ((T ^ (γ n)) f) ⊤ μ := by
    rw [eLpNorm_weightedCompositionLinfty_pow]
    refine one_le_eLpNorm_top_of_ae_on_set ?_ (hA_pos n) ?_
    · exact ((Complex.continuous_ofReal.measurable.comp
        (measurable_compBackwardWeightProd α hw_meas (γ n))).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable f)
    · filter_upwards [hf] with x hx hxA
      rw [compLowerBoundFn_of_mem α w γ hA_disj hxA] at hx
      have hpos : 0 < compBackwardWeightProd α w (γ n) x :=
        compBackwardWeightProd_pos α hw_pos (γ n) x
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hx
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      have hmul := mul_le_mul_of_nonneg_left hx hpos.le
      rwa [mul_inv_cancel₀ hpos.ne'] at hmul
  have htr := ENNReal.toReal_mono (Lp.eLpNorm_ne_top ((T ^ (γ n)) f)) h1
  simpa using htr

/-- **Theorem 3.13** (lines 556–572): If $j_{\alpha, w} \in L^\infty(\Omega, \mu)$, then
$\{f \in L^\infty(\Omega, \mu) : \forall n \in \mathbb{N},
  \|T_{\alpha, w, \infty}^{\gamma_n} f\|_\infty \ge 1\}$
is not $\sigma$-porous in $L^\infty(\Omega, \mu)$. -/
theorem not_isSigmaPorous_weightedCompositionLinfty_norm_ge_one (μ : Measure Ω) (α : Ω ≃ᵐ Ω)
    (hα : QuasiMeasurePreserving α μ μ) (hα_symm : QuasiMeasurePreserving α.symm μ μ)
    (w : Ω → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M) (γ : ℕ → ℕ) {A : ℕ → Set Ω}
    (hA_disj : Pairwise (Disjoint on A)) (hA_pos : ∀ n : ℕ, μ (A n) ≠ 0)
    (hj : MemLp (compLowerBoundFn α w γ A) ⊤ μ) :
    ¬ IsSigmaPorous
      {f : Lp ℂ ⊤ μ | ∀ n : ℕ,
        1 ≤ ‖(weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd ^ (γ n)) f‖} := by
  intro hpor
  refine not_isSigmaPorous_gammaSetLinfty μ (hj.toLp (compLowerBoundFn α w γ A))
    (hpor.subset ?_)
  intro f hf n
  rw [mem_gammaSetLpUniv_iff] at hf
  have hf' : ∀ᵐ x ∂μ, ‖compLowerBoundFn α w γ A x‖ ≤ ‖f x‖ := by
    filter_upwards [hf, hj.coeFn_toLp] with x hx1 hx2
    rwa [← hx2]
  exact one_le_norm_weightedCompositionLinfty_pow_of_ae_le μ α hα hα_symm w hw_meas hw_pos hw_bdd
    γ hA_disj hA_pos hf' n

/-- **Theorem 3.13** (lines 556–572): Under the hypotheses of Theorem 3.13, the set of
non-hypercyclic vectors for $\{T_{\alpha, w, \infty}^{\gamma_n}\}_{n \in \mathbb{N}}$ in
$L^\infty(\Omega, \mu)$ is not $\sigma$-porous. -/
theorem not_isSigmaPorous_nonHypercyclicVectors_weightedCompositionLinfty (μ : Measure Ω)
    (α : Ω ≃ᵐ Ω) (hα : QuasiMeasurePreserving α μ μ)
    (hα_symm : QuasiMeasurePreserving α.symm μ μ) (w : Ω → ℝ) (hw_meas : Measurable w)
    (hw_pos : ∀ x, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M) (γ : ℕ → ℕ) {A : ℕ → Set Ω}
    (hA_disj : Pairwise (Disjoint on A)) (hA_pos : ∀ n : ℕ, μ (A n) ≠ 0)
    (hj : MemLp (compLowerBoundFn α w γ A) ⊤ μ) :
    ¬ IsSigmaPorous
      (nonHypercyclicVectors fun n : ℕ ↦
        weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd ^ (γ n)) := by
  intro hpor
  refine not_isSigmaPorous_weightedCompositionLinfty_norm_ge_one μ α hα hα_symm w hw_meas hw_pos
    hw_bdd γ hA_disj hA_pos hj (hpor.subset ?_)
  intro f hf
  exact mem_nonHypercyclicVectors_of_norm_ge zero_lt_one hf

end Theorem313

/-! ### Section 3: Corollaries 3.14 and 3.15 (Group and Integer Weighted Translations) -/

section GroupAndIntTranslations

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]

/-- Left multiplication by `a : G` as a measurable equivalence `G ≃ᵐ G` (line 554). -/
def mulLeftMeasurableEquiv (a : G) : G ≃ᵐ G :=
  MeasurableEquiv.mulLeft a

@[simp]
theorem mulLeftMeasurableEquiv_apply (a x : G) :
    mulLeftMeasurableEquiv a x = a * x :=
  rfl

@[simp]
theorem mulLeftMeasurableEquiv_symm_apply (a x : G) :
    (mulLeftMeasurableEquiv a).symm x = a⁻¹ * x :=
  rfl

/-- Iterates of `(mulLeftMeasurableEquiv a).symm` act by left multiplication by `(a ^ k)⁻¹`. -/
theorem symm_iterate_mulLeftMeasurableEquiv (a : G) (k : ℕ) (x : G) :
    ((mulLeftMeasurableEquiv a).symm^[k]) x = (a ^ k)⁻¹ * x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', mulLeftMeasurableEquiv_symm_apply, ih, pow_succ,
      mul_inv_rev, mul_assoc]

/-- The group weighted translation operator $T_{a, w, \infty}$ on $L^\infty(G, \mu)$
(line 554 and Corollary 3.14, lines 574–578). -/
noncomputable def groupWeightedTranslationLinfty (μ : Measure G) [μ.IsMulLeftInvariant]
    (a : G) (w : G → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M) :
    Lp ℂ ⊤ μ →L[ℂ] Lp ℂ ⊤ μ :=
  weightedCompositionLinfty μ (mulLeftMeasurableEquiv a)
    (measurePreserving_mul_left μ a).quasiMeasurePreserving
    (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving
    w hw_meas hw_pos hw_bdd

/-- Evaluating `compBackwardWeightProd (mulLeftMeasurableEquiv a) w n` at `a ^ (n + 1)` yields
$\prod_{k=1}^n w(a^k)$ (Corollary 3.14, line 576). -/
theorem compBackwardWeightProd_mulLeftMeasurableEquiv_pow_succ (a : G) (w : G → ℝ) (n : ℕ) :
    compBackwardWeightProd (mulLeftMeasurableEquiv a) w n (a ^ (n + 1)) =
      ∏ k ∈ Finset.Icc 1 n, w (a ^ k) := by
  unfold compBackwardWeightProd
  have hterm :
      ∏ k ∈ Finset.Icc 1 n, w (((mulLeftMeasurableEquiv a).symm^[k]) (a ^ (n + 1))) =
        ∏ k ∈ Finset.Icc 1 n, w (a ^ (n + 1 - k)) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hsplit : n + 1 = k + (n + 1 - k) := (Nat.add_sub_of_le (by omega)).symm
    rw [symm_iterate_mulLeftMeasurableEquiv, hsplit, pow_add, inv_mul_cancel_left,
      Nat.add_sub_cancel_left]
  rw [hterm]
  refine Finset.prod_bij (fun k _ ↦ n + 1 - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rcases Finset.mem_Icc.mp hk₁ with ⟨_, hkn₁⟩
    rcases Finset.mem_Icc.mp hk₂ with ⟨_, hkn₂⟩
    omega
  · intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
    refine ⟨n + 1 - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma exists_disjoint_open_infinite_step {X : Type*} [TopologicalSpace X] [T2Space X]
    {V : Set X} (hV_open : IsOpen V) (hV_inf : V.Infinite) :
    ∃ U V' : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ V ∧
      IsOpen V' ∧ V'.Infinite ∧ V' ⊆ V ∧ Disjoint U V' := by
  rcases hV_inf.nontrivial with ⟨p, hp, q, hq, hpq⟩
  rcases t2_separation hpq with ⟨A, B, hA, hB, hpA, hqB, hAB⟩
  let VA : Set X := V ∩ A
  let VB : Set X := V ∩ B
  have hVA_open : IsOpen VA := hV_open.inter hA
  have hVB_open : IsOpen VB := hV_open.inter hB
  have hdisj : Disjoint VA VB := hAB.mono inter_subset_right inter_subset_right
  by_cases hfin : VA.Finite
  · exact ⟨VA, V \ VA, hVA_open, ⟨p, hp, hpA⟩, inter_subset_left,
      hV_open.sdiff hfin.isClosed, hV_inf.sdiff hfin, sdiff_subset, disjoint_sdiff_self_right⟩
  · exact ⟨VB, VA, hVB_open, ⟨q, hq, hqB⟩, inter_subset_left,
      hVA_open, hfin, inter_subset_left, hdisj.symm⟩

private lemma exists_pairwise_disjoint_open_of_infinite {X : Type*} [TopologicalSpace X]
    [T2Space X] [Infinite X] :
    ∃ U : ℕ → Set X, (∀ n : ℕ, IsOpen (U n)) ∧ (∀ n : ℕ, (U n).Nonempty) ∧
      Pairwise (Disjoint on U) := by
  classical
  let State := {p : Set X × Set X // IsOpen p.1 ∧ p.1.Nonempty ∧ IsOpen p.2 ∧ p.2.Infinite ∧
    Disjoint p.1 p.2}
  have hstep : ∀ V : Set X, IsOpen V → V.Infinite →
      ∃ s : State, s.1.1 ⊆ V ∧ s.1.2 ⊆ V := by
    intro V hVo hVi
    rcases exists_disjoint_open_infinite_step hVo hVi with
      ⟨U, V', hUo, hUne, hUV, hV'o, hV'i, hV'V, hdisj⟩
    exact ⟨⟨(U, V'), hUo, hUne, hV'o, hV'i, hdisj⟩, hUV, hV'V⟩
  let s0 : State := Classical.choose (hstep Set.univ isOpen_univ Set.infinite_univ)
  let next : State → State := fun s ↦
    Classical.choose (hstep s.1.2 s.2.2.2.1 s.2.2.2.2.1)
  have hnext_sub1 (s : State) : (next s).1.1 ⊆ s.1.2 :=
    (Classical.choose_spec (hstep s.1.2 s.2.2.2.1 s.2.2.2.2.1)).1
  have hnext_sub2 (s : State) : (next s).1.2 ⊆ s.1.2 :=
    (Classical.choose_spec (hstep s.1.2 s.2.2.2.1 s.2.2.2.2.1)).2
  let seq : ℕ → State := fun n ↦ Nat.recOn n s0 (fun _ s ↦ next s)
  have hsub_tail : ∀ m n : ℕ, m < n → (seq n).1.1 ⊆ (seq m).1.2 ∧ (seq n).1.2 ⊆ (seq m).1.2 := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hmk : m = k
      · subst hmk
        exact ⟨hnext_sub1 (seq m), hnext_sub2 (seq m)⟩
      · have hlt : m < k := by omega
        rcases ih hlt with ⟨_, hk2⟩
        exact ⟨(hnext_sub1 (seq k)).trans hk2, (hnext_sub2 (seq k)).trans hk2⟩
  refine ⟨fun n ↦ (seq n).1.1, fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2.1, ?_⟩
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact (seq m).2.2.2.2.2.mono_right (hsub_tail m n hlt).1
  · exact ((seq n).2.2.2.2.2.mono_right (hsub_tail n m hgt).1).symm

private lemma not_isHypercyclicVectorSeq_of_pairwise_disjoint_pos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {U : ℕ → Set Ω} (hU_meas : ∀ n : ℕ, MeasurableSet (U n))
    (hU_disj : Pairwise (Disjoint on U)) (hU_pos : ∀ n : ℕ, μ (U n) ≠ 0)
    (T : ℕ → Lp ℂ ⊤ μ →L[ℂ] Lp ℂ ⊤ μ) (x : Lp ℂ ⊤ μ) :
    ¬ IsHypercyclicVectorSeq T x := by
  classical
  let E : Set ℕ → Set Ω := fun S ↦ ⋃ n ∈ S, U n
  have hE_meas (S : Set ℕ) : MeasurableSet (E S) :=
    MeasurableSet.biUnion (Set.to_countable S) fun n _ ↦ hU_meas n
  let φ : Set ℕ → Lp ℂ ⊤ μ := fun S ↦ linftyIndicator μ (E S) (hE_meas S)
  have hsep : ∀ S₁ S₂ : Set ℕ, S₁ ≠ S₂ → (1 : ℝ) ≤ dist (φ S₁) (φ S₂) := by
    intro S₁ S₂ hne
    have hdiff : ∃ k : ℕ, (k ∈ S₁ ∧ k ∉ S₂) ∨ (k ∈ S₂ ∧ k ∉ S₁) := by
      by_contra hall
      push Not at hall
      apply hne
      ext k
      exact ⟨(hall k).1, (hall k).2⟩
    rcases hdiff with ⟨k, ⟨hk1, hk2⟩ | ⟨hk2, hk1⟩⟩
    · rw [dist_eq_norm, Lp.norm_def]
      have h1 : (1 : ℝ≥0∞) ≤ eLpNorm (⇑(φ S₁ - φ S₂)) ⊤ μ := by
        refine one_le_eLpNorm_top_of_ae_on_set (Lp.aestronglyMeasurable _) (hU_pos k) ?_
        filter_upwards [Lp.coeFn_sub (φ S₁) (φ S₂), coeFn_linftyIndicator μ (E S₁) (hE_meas S₁),
          coeFn_linftyIndicator μ (E S₂) (hE_meas S₂)] with y hy hy1 hy2 hyU
        have hyE1 : y ∈ E S₁ := Set.mem_biUnion hk1 hyU
        have hyE2 : y ∉ E S₂ := by
          intro hmem
          rcases Set.mem_iUnion₂.mp hmem with ⟨m, hm2, hyUm⟩
          have hkm : k ≠ m := fun h ↦ hk2 (h ▸ hm2)
          exact Set.disjoint_left.mp (hU_disj hkm) hyU hyUm
        rw [hy, Pi.sub_apply, hy1, hy2, Set.indicator_of_mem hyE1, Set.indicator_of_notMem hyE2,
          sub_zero, norm_one]
      simpa using ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h1
    · rw [dist_comm, dist_eq_norm, Lp.norm_def]
      have h1 : (1 : ℝ≥0∞) ≤ eLpNorm (⇑(φ S₂ - φ S₁)) ⊤ μ := by
        refine one_le_eLpNorm_top_of_ae_on_set (Lp.aestronglyMeasurable _) (hU_pos k) ?_
        filter_upwards [Lp.coeFn_sub (φ S₂) (φ S₁), coeFn_linftyIndicator μ (E S₂) (hE_meas S₂),
          coeFn_linftyIndicator μ (E S₁) (hE_meas S₁)] with y hy hy2 hy1 hyU
        have hyE2 : y ∈ E S₂ := Set.mem_biUnion hk2 hyU
        have hyE1 : y ∉ E S₁ := by
          intro hmem
          rcases Set.mem_iUnion₂.mp hmem with ⟨m, hm1, hyUm⟩
          have hkm : k ≠ m := fun h ↦ hk1 (h ▸ hm1)
          exact Set.disjoint_left.mp (hU_disj hkm) hyU hyUm
        rw [hy, Pi.sub_apply, hy2, hy1, Set.indicator_of_mem hyE2, Set.indicator_of_notMem hyE1,
          sub_zero, norm_one]
      simpa using ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h1
  intro hx
  have hnear : ∀ S : Set ℕ, ∃ n : ℕ, dist (T n x) (φ S) < 1 / 2 := by
    intro S
    rcases Metric.dense_iff.mp hx (φ S) (1 / 2) (by norm_num) with ⟨_, hdist, n, rfl⟩
    exact ⟨n, hdist⟩
  choose ψ hψ using hnear
  have hψ_inj : Function.Injective ψ := by
    intro S₁ S₂ heq
    by_contra hne
    have h1 : (1 : ℝ) ≤ dist (φ S₁) (φ S₂) := hsep S₁ S₂ hne
    have htri : dist (φ S₁) (φ S₂) ≤ dist (φ S₁) (T (ψ S₁) x) + dist (T (ψ S₂) x) (φ S₂) := by
      rw [heq]
      exact dist_triangle (φ S₁) (T (ψ S₂) x) (φ S₂)
    have hd1 : dist (φ S₁) (T (ψ S₁) x) < 1 / 2 := by simpa [dist_comm] using hψ S₁
    have hd2 : dist (T (ψ S₂) x) (φ S₂) < 1 / 2 := hψ S₂
    linarith
  let D : Set ℕ := {n : ℕ | ∃ S : Set ℕ, ψ S = n ∧ n ∉ S}
  by_cases hmem : ψ D ∈ D
  · have hD : ψ D ∈ D := hmem
    rcases hmem with ⟨S, hSD, hnot⟩
    exact hnot (hψ_inj hSD ▸ hD)
  · exact hmem ⟨D, rfl, hmem⟩

private lemma isClosed_nonnegRay (z : ℂ) :
    IsClosed {u : ℂ | ∃ r : ℝ, 0 ≤ r ∧ u = (r : ℂ) * z} := by
  by_cases hz : z = 0
  · subst hz
    have heq : {u : ℂ | ∃ r : ℝ, 0 ≤ r ∧ u = (r : ℂ) * 0} = {0} := by
      ext u
      simp only [mul_zero, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨0, le_rfl, h⟩⟩
    rw [heq]
    exact isClosed_singleton
  · rw [← isSeqClosed_iff_isClosed]
    intro u w hu hlim
    choose r hr0 hru using hu
    have hr_eq (n : ℕ) : r n = ‖u n‖ / ‖z‖ := by
      rw [hru n, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr0 n),
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)]
    have hr_lim : Tendsto r atTop (𝓝 (‖w‖ / ‖z‖)) := by
      have hnorm := hlim.norm.div_const ‖z‖
      exact hnorm.congr fun n ↦ (hr_eq n).symm
    have hmul_lim : Tendsto (fun n : ℕ ↦ (r n : ℂ) * z) atTop
        (𝓝 (((‖w‖ / ‖z‖ : ℝ) : ℂ) * z)) :=
      (Complex.continuous_ofReal.tendsto _ |>.comp hr_lim).mul tendsto_const_nhds
    have hw_eq : w = ((‖w‖ / ‖z‖ : ℝ) : ℂ) * z :=
      tendsto_nhds_unique hlim (hmul_lim.congr fun n ↦ (hru n).symm)
    exact ⟨‖w‖ / ‖z‖, div_nonneg (norm_nonneg w) (norm_nonneg z), hw_eq⟩

private lemma subsingleton_line_inter_nonnegRay (z : ℂ) :
    {t : ℝ | (1 : ℂ) + (t : ℂ) * Complex.I ∈
      {u : ℂ | ∃ r : ℝ, 0 ≤ r ∧ u = (r : ℂ) * z}}.Subsingleton := by
  rintro t₁ ⟨r₁, _, h1⟩ t₂ ⟨r₂, _, h2⟩
  have hre1 : (1 : ℝ) = r₁ * z.re := by
    have := congrArg Complex.re h1
    simpa using this
  have hre2 : (1 : ℝ) = r₂ * z.re := by
    have := congrArg Complex.re h2
    simpa using this
  have hzre : z.re ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hre1
    norm_num at hre1
  have hr : r₁ = r₂ := mul_right_cancel₀ hzre (hre1.symm.trans hre2)
  have h12 : (1 : ℂ) + (t₁ : ℂ) * Complex.I = (1 : ℂ) + (t₂ : ℂ) * Complex.I := by
    rw [h1, h2, hr]
  have him := congrArg Complex.im h12
  simpa using him

private lemma not_isHypercyclicVectorSeq_groupWeightedTranslationLinfty_of_finite
    [TopologicalSpace G] [T2Space G] [BorelSpace G] [Finite G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (a : G) (w : G → ℝ) (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M) (γ : ℕ → ℕ) (f : Lp ℂ ⊤ μ) :
    ¬ IsHypercyclicVectorSeq
      (fun n : ℕ ↦ groupWeightedTranslationLinfty μ a w hw_meas hw_pos hw_bdd ^ (γ n)) f := by
  have : DiscreteTopology G := Finite.instDiscreteTopology
  have hμ_pos (x : G) : μ ({x} : Set G) ≠ 0 :=
    (isOpen_discrete ({x} : Set G)).measure_ne_zero μ (singleton_nonempty x)
  have hae_iff : ∀ {P : G → Prop}, (∀ᵐ x ∂μ, P x) ↔ ∀ x : G, P x := by
    intro P
    refine ⟨fun h x ↦ by_contra fun hx ↦ ?_, Eventually.of_forall⟩
    have h0 : μ {y | ¬ P y} = 0 := ae_iff.mp h
    exact hμ_pos x (measure_mono_null (singleton_subset_iff.mpr hx) h0)
  let R : Set ℂ := ⋃ g : G, {u : ℂ | ∃ r : ℝ, 0 ≤ r ∧ u = (r : ℂ) * f g}
  have hR_closed : IsClosed R := isClosed_iUnion_of_finite fun g ↦ isClosed_nonnegRay (f g)
  have hfin_line : {t : ℝ | (1 : ℂ) + (t : ℂ) * Complex.I ∈ R}.Finite := by
    have heq : {t : ℝ | (1 : ℂ) + (t : ℂ) * Complex.I ∈ R} =
        ⋃ g : G, {t : ℝ | (1 : ℂ) + (t : ℂ) * Complex.I ∈
          {u : ℂ | ∃ r : ℝ, 0 ≤ r ∧ u = (r : ℂ) * f g}} := by
      ext t
      simp [R]
    rw [heq]
    exact Set.finite_iUnion fun g ↦ (subsingleton_line_inter_nonnegRay (f g)).finite
  have hne_compl : (Set.univ \ {t : ℝ | (1 : ℂ) + (t : ℂ) * Complex.I ∈ R}).Nonempty :=
    (Set.infinite_univ.sdiff hfin_line).nonempty
  rcases hne_compl with ⟨t₀, _, ht₀⟩
  let w₀ : ℂ := (1 : ℂ) + (t₀ : ℂ) * Complex.I
  have hw₀_notMem : w₀ ∉ R := ht₀
  rcases Metric.isOpen_iff.mp hR_closed.isOpen_compl w₀ hw₀_notMem with ⟨ε, hε_pos, hball⟩
  let h₀ : Lp ℂ ⊤ μ := w₀ • linftyIndicator μ ({1} : Set G) (measurableSet_singleton 1)
  refine mem_nonHypercyclicVectors_of_dist_ge h₀ hε_pos fun n ↦ ?_
  let T := groupWeightedTranslationLinfty μ a w hw_meas hw_pos hw_bdd
  have hTn_val : ((T ^ (γ n)) f) (1 : G) ∈ R := by
    have hcoe := hae_iff.mp (coeFn_weightedCompositionLinfty_pow μ (mulLeftMeasurableEquiv a)
      (measurePreserving_mul_left μ a).quasiMeasurePreserving
      (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving
      w hw_meas hw_pos hw_bdd (γ n) f) (1 : G)
    have hiter : ((mulLeftMeasurableEquiv a)^[γ n]) (1 : G) = a ^ (γ n) := by
      have hgeneral : ∀ m : ℕ, ∀ x : G, ((mulLeftMeasurableEquiv a)^[m]) x = a ^ m * x := by
        intro m
        induction m with
        | zero => intro x; simp
        | succ m ih =>
          intro x
          rw [Function.iterate_succ_apply', mulLeftMeasurableEquiv_apply, ih, pow_succ', mul_assoc]
      rw [hgeneral, mul_one]
    have hprod_nonneg : 0 ≤ compForwardWeightProd (mulLeftMeasurableEquiv a) w (γ n) (1 : G) :=
      Finset.prod_nonneg fun k _ ↦ (hw_pos _).le
    dsimp only [T, groupWeightedTranslationLinfty]
    rw [hcoe]
    dsimp only
    rw [hiter]
    exact Set.mem_iUnion.mpr ⟨a ^ (γ n), compForwardWeightProd (mulLeftMeasurableEquiv a) w (γ n) 1,
      hprod_nonneg, rfl⟩
  have hdist_pt : ε ≤ ‖((T ^ (γ n)) f) (1 : G) - w₀‖ := by
    by_contra hlt
    push Not at hlt
    exact hball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt) hTn_val
  have hsub_one : ((T ^ (γ n)) f - h₀) (1 : G) = ((T ^ (γ n)) f) (1 : G) - w₀ := by
    have h1 := hae_iff.mp (Lp.coeFn_sub ((T ^ (γ n)) f) h₀) (1 : G)
    have h2 := hae_iff.mp (Lp.coeFn_smul w₀
      (linftyIndicator μ ({1} : Set G) (measurableSet_singleton 1))) (1 : G)
    have h3 := hae_iff.mp
      (coeFn_linftyIndicator μ ({1} : Set G) (measurableSet_singleton 1)) (1 : G)
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3,
      Set.indicator_of_mem (Set.mem_singleton (1 : G)), mul_one]
  change ε ≤ ‖(T ^ (γ n)) f - h₀‖
  rw [Lp.norm_def]
  have hle_enn : ENNReal.ofReal ε ≤ eLpNorm (⇑((T ^ (γ n)) f - h₀)) ⊤ μ := by
    have hscale : (1 : ℝ≥0∞) ≤ eLpNorm (fun x : G ↦ ((ε⁻¹ : ℝ) : ℂ) * ((T ^ (γ n)) f - h₀) x)
        ⊤ μ := by
      refine one_le_eLpNorm_top_of_ae_on_set
        (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable _)) (hμ_pos 1) ?_
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [Set.mem_singleton_iff.mp hx, hsub_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
      calc
        (1 : ℝ) = ε⁻¹ * ε := (inv_mul_cancel₀ hε_pos.ne').symm
        _ ≤ ε⁻¹ * ‖((T ^ (γ n)) f) 1 - w₀‖ :=
          mul_le_mul_of_nonneg_left hdist_pt (inv_nonneg.mpr hε_pos.le)
    change (1 : ℝ≥0∞) ≤ eLpNorm (((ε⁻¹ : ℝ) : ℂ) • (⇑((T ^ (γ n)) f - h₀))) ⊤ μ at hscale
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)] at hscale
    have hmul := mul_le_mul_of_nonneg_left hscale (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal ε)
    rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul hε_pos.le, mul_inv_cancel₀ hε_pos.ne',
      ENNReal.ofReal_one, one_mul] at hmul
    exact hmul
  have htoReal := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hle_enn
  rwa [ENNReal.toReal_ofReal hε_pos.le] at htoReal

/-- **Corollary 3.14** (lines 574–578): Let $G$ be a Hausdorff group with a left-invariant measure
$\mu$ that is positive on nonempty open sets (in particular, any locally compact Hausdorff
topological group equipped with a left Haar measure `[μ.IsHaarMeasure]`), let $a \in G$, let
$\gamma : \mathbb{N} \to \mathbb{N}$, and let $w : G \to (0, \infty)$ be a bounded measurable
weight. Then the set of all non-hypercyclic vectors of $\{T_{a, w, \infty}^{\gamma_n}\}_{n \in
\mathbb{N}}$ on $L^\infty(G, \mu)$ is not $\sigma$-porous. -/
theorem not_isSigmaPorous_nonHypercyclicVectors_groupWeightedTranslationLinfty
    [TopologicalSpace G] [T2Space G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (a : G) (w : G → ℝ) (hw_meas : Measurable w)
    (hw_pos : ∀ x, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M)
    (γ : ℕ → ℕ) :
    ¬ IsSigmaPorous
      (nonHypercyclicVectors fun n : ℕ ↦
        groupWeightedTranslationLinfty μ a w hw_meas hw_pos hw_bdd ^ (γ n)) := by
  refine not_isSigmaPorous_of_subset (E := gammaSetLpUniv ⊤ μ (0 : Lp ℂ ⊤ μ)) ?_
    (not_isSigmaPorous_gammaSetLinfty μ 0)
  intro f _
  by_cases hinf : Infinite G
  · have : Infinite G := hinf
    rcases exists_pairwise_disjoint_open_of_infinite (X := G) with ⟨U, hU_open, hU_ne, hU_disj⟩
    exact not_isHypercyclicVectorSeq_of_pairwise_disjoint_pos μ
      (fun n ↦ (hU_open n).measurableSet) hU_disj
      (fun n ↦ (hU_open n).measure_ne_zero μ (hU_ne n)) _ f
  · have : Finite G := not_infinite_iff_finite.mp hinf
    exact not_isHypercyclicVectorSeq_groupWeightedTranslationLinfty_of_finite μ a w hw_meas
      hw_pos hw_bdd γ f

/-- **Corollary 3.14** (single-operator specialization $\gamma_n = n$, lines 574–578): For any
locally compact Hausdorff group $G$ with left Haar measure $\mu$ (more generally, any Hausdorff
group with `[μ.IsMulLeftInvariant]` and `[μ.IsOpenPosMeasure]`), any $a \in G$, and any bounded
measurable weight $w : G \to (0, \infty)$, the set of all non-hypercyclic vectors of the operator
$T_{a, w, \infty}$ on $L^\infty(G, \mu)$ is not $\sigma$-porous. -/
theorem not_isSigmaPorous_nonHypercyclicVectors_single_groupWeightedTranslationLinfty
    [TopologicalSpace G] [T2Space G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (a : G) (w : G → ℝ) (hw_meas : Measurable w)
    (hw_pos : ∀ x, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M) :
    ¬ IsSigmaPorous
      (nonHypercyclicVectors fun n : ℕ ↦
        groupWeightedTranslationLinfty μ a w hw_meas hw_pos hw_bdd ^ n) :=
  not_isSigmaPorous_nonHypercyclicVectors_groupWeightedTranslationLinfty μ a w hw_meas hw_pos
    hw_bdd id

/-- The integer weighted translation operator $T_{1, w, \infty}$ on $\ell^\infty(\mathbb{Z}) =
L^\infty(\mathbb{Z}, \text{count})$ from Corollary 3.15 (lines 580–584). -/
noncomputable def intWeightedTranslationLinfty (w : ℤ → ℝ) (hw_pos : ∀ n : ℤ, 0 < w n)
    (hw_bdd : ∃ M : ℝ, ∀ n : ℤ, w n ≤ M) :
    Lp ℂ ⊤ (Measure.count : Measure ℤ) →L[ℂ] Lp ℂ ⊤ (Measure.count : Measure ℤ) :=
  weightedCompositionLinfty (Measure.count : Measure ℤ) (MeasurableEquiv.addLeft (1 : ℤ))
    (measurePreserving_add_left (Measure.count : Measure ℤ) (1 : ℤ)).quasiMeasurePreserving
    (measurePreserving_add_left (Measure.count : Measure ℤ) (-1 : ℤ)).quasiMeasurePreserving
    w (Measurable.of_discrete) hw_pos hw_bdd

/-- Iterates of `(MeasurableEquiv.addLeft (1 : ℤ)).symm` act by subtracting `(k : ℤ)`. -/
theorem symm_iterate_addLeft_one_int (k : ℕ) (x : ℤ) :
    ((MeasurableEquiv.addLeft (1 : ℤ)).symm^[k]) x = x - (k : ℤ) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, MeasurableEquiv.symm_addLeft,
      MeasurableEquiv.coe_addLeft]
    push_cast
    ring

/-- Evaluating `compBackwardWeightProd (MeasurableEquiv.addLeft 1) w n` at `(n + 1 : ℤ)` yields
$\prod_{k=1}^n w_k$ (Corollary 3.15, line 582). -/
theorem compBackwardWeightProd_addLeft_one_int (w : ℤ → ℝ) (n : ℕ) :
    compBackwardWeightProd (MeasurableEquiv.addLeft (1 : ℤ)) w n (n + 1 : ℤ) =
      ∏ k ∈ Finset.Icc 1 n, w (k : ℤ) := by
  unfold compBackwardWeightProd
  have hterm :
      ∏ k ∈ Finset.Icc 1 n, w (((MeasurableEquiv.addLeft (1 : ℤ)).symm^[k]) (n + 1 : ℤ)) =
        ∏ k ∈ Finset.Icc 1 n, w ((n + 1 - k : ℕ) : ℤ) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n + 1 := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    rw [symm_iterate_addLeft_one_int, Nat.cast_sub hle]
    push_cast
    rfl
  rw [hterm]
  refine Finset.prod_bij (fun k _ ↦ n + 1 - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rcases Finset.mem_Icc.mp hk₁ with ⟨_, hkn₁⟩
    rcases Finset.mem_Icc.mp hk₂ with ⟨_, hkn₂⟩
    omega
  · intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
    refine ⟨n + 1 - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

/-- **Corollary 3.15** (lines 580–584): For the integer weighted translation operator
$T_{1, w, \infty}$ on $\ell^\infty(\mathbb{Z}) = L^\infty(\mathbb{Z}, \text{count})$ and any
sequence $\gamma : \mathbb{N} \to \mathbb{N}$, the set of all non-hypercyclic vectors for
$\{T_{1, w, \infty}^{\gamma_n}\}_{n \in \mathbb{N}}$ is not $\sigma$-porous in
$\ell^\infty(\mathbb{Z})$. -/
theorem not_isSigmaPorous_nonHypercyclicVectors_intWeightedTranslationLinfty
    (w : ℤ → ℝ) (hw_pos : ∀ n : ℤ, 0 < w n) (hw_bdd : ∃ M : ℝ, ∀ n : ℤ, w n ≤ M)
    (γ : ℕ → ℕ) :
    ¬ IsSigmaPorous
      (nonHypercyclicVectors fun n : ℕ ↦
        intWeightedTranslationLinfty w hw_pos hw_bdd ^ (γ n)) := by
  refine not_isSigmaPorous_of_subset (E := gammaSetLpUniv ⊤ (Measure.count : Measure ℤ) 0) ?_
    (not_isSigmaPorous_gammaSetLinfty (Measure.count : Measure ℤ) 0)
  intro f _
  refine not_isHypercyclicVectorSeq_of_pairwise_disjoint_pos (Measure.count : Measure ℤ)
    (U := fun n : ℕ ↦ {(n : ℤ)})
    (fun n ↦ measurableSet_singleton (n : ℤ))
    (fun m n hmn ↦ by
      rw [Function.onFun, Set.disjoint_singleton]
      exact fun heq ↦ hmn (Int.ofNat.inj heq))
    (fun n ↦ by simp) _ f

end GroupAndIntTranslations

/-! ### Section 4: Theorem 3.16 (`\label{317}`, lines 586–607) -/

section Theorem316

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measurableSet_image_iterate (α : Ω ≃ᵐ Ω) (n : ℕ) {F : Set Ω}
    (hF : MeasurableSet F) :
    MeasurableSet ((α^[n]) '' F) := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    rw [Function.iterate_succ', Set.image_comp]
    exact α.measurableEmbedding.measurableSet_image.mpr ih

/-- Norm lower bound from the proof of **Theorem 3.16** (`\label{317}`, lines 597–606): if
$F \subseteq \Omega$ has $\mu(F) \neq 0$, $\alpha^n(F) \cap F = \varnothing$ for $n \ge N$,
$\prod_{k=1}^n w(\alpha^{-k}(t)) \ge \beta > 0$ for $n \ge N$ and $t \in F$, and
$|f| \ge \beta^{-1} \chi_F$ almost everywhere, then
$\|T_{\alpha, w, \infty}^n f - \chi_F\|_\infty \ge 1$ for every $n \ge N$. -/
theorem one_le_norm_weightedCompositionLinfty_pow_sub_indicator_of_ae_le (μ : Measure Ω)
    (α : Ω ≃ᵐ Ω) (hα : QuasiMeasurePreserving α μ μ)
    (hα_symm : QuasiMeasurePreserving α.symm μ μ) (w : Ω → ℝ) (hw_meas : Measurable w)
    (hw_pos : ∀ x, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M)
    {F : Set Ω} (hF_meas : MeasurableSet F) (hF0 : μ F ≠ 0) {N : ℕ} {β : ℝ} (hβ : 0 < β)
    (hdisj : ∀ n ≥ N, Disjoint ((α^[n]) '' F) F)
    (hβ_le : ∀ n ≥ N, ∀ t ∈ F, β ≤ compBackwardWeightProd α w n t)
    {f : Lp ℂ ⊤ μ} (hf : ∀ᵐ x ∂μ, ‖F.indicator (fun _ ↦ ((β⁻¹ : ℝ) : ℂ)) x‖ ≤ ‖f x‖)
    {n : ℕ} (hn : N ≤ n) :
    1 ≤ ‖(weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd ^ n) f -
      linftyIndicator μ F hF_meas‖ := by
  let T := weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd
  rw [Lp.norm_def]
  have h1 : (1 : ℝ≥0∞) ≤ eLpNorm ((T ^ n) f - linftyIndicator μ F hF_meas) ⊤ μ := by
    rw [eLpNorm_weightedCompositionLinfty_pow_sub_indicator μ α hα hα_symm w hw_meas hw_pos hw_bdd
      n f (coeFn_linftyIndicator μ F hF_meas)]
    have hFn_meas : MeasurableSet ((α^[n]) '' F) :=
      measurableSet_image_iterate α n hF_meas
    refine one_le_eLpNorm_top_of_ae_on_set ?_ hF0 ?_
    · exact (((Complex.continuous_ofReal.measurable.comp
        (measurable_compBackwardWeightProd α hw_meas n)).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable f)).sub (aestronglyMeasurable_const.indicator hFn_meas)
    · filter_upwards [hf] with x hx hxF
      have hx_not_img : x ∉ (α^[n]) '' F :=
        Set.disjoint_right.mp (hdisj n hn) hxF
      rw [Set.indicator_of_notMem hx_not_img, sub_zero]
      rw [Set.indicator_of_mem hxF, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hβ.le)] at hx
      have hpos : 0 < compBackwardWeightProd α w n x :=
        compBackwardWeightProd_pos α hw_pos n x
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      calc
        (1 : ℝ) = β * β⁻¹ := (mul_inv_cancel₀ hβ.ne').symm
        _ ≤ compBackwardWeightProd α w n x * ‖f x‖ :=
          mul_le_mul (hβ_le n hn x hxF) hx (inv_nonneg.mpr hβ.le) hpos.le
  have htr := ENNReal.toReal_mono
    (Lp.eLpNorm_ne_top ((T ^ n) f - linftyIndicator μ F hF_meas)) h1
  simpa using htr

/-- **Theorem 3.16** (`\label{317}`, lines 586–607): Under the hypotheses of Theorem 3.16, the set
$\{f \in L^\infty(\Omega, \mu) : \forall n \ge N,
  \|T_{\alpha, w, \infty}^n f - \chi_F\|_\infty \ge 1\}$
is not $\sigma$-porous in $L^\infty(\Omega, \mu)$. -/
theorem not_isSigmaPorous_weightedCompositionLinfty_sub_indicator (μ : Measure Ω)
    (α : Ω ≃ᵐ Ω) (hα : QuasiMeasurePreserving α μ μ)
    (hα_symm : QuasiMeasurePreserving α.symm μ μ) (w : Ω → ℝ) (hw_meas : Measurable w)
    (hw_pos : ∀ x, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M)
    {F : Set Ω} (hF_meas : MeasurableSet F) (hF0 : μ F ≠ 0) {N : ℕ} {β : ℝ} (hβ : 0 < β)
    (hdisj : ∀ n ≥ N, Disjoint ((α^[n]) '' F) F)
    (hβ_le : ∀ n ≥ N, ∀ t ∈ F, β ≤ compBackwardWeightProd α w n t) :
    ¬ IsSigmaPorous
      {f : Lp ℂ ⊤ μ | ∀ n ≥ N,
        1 ≤ ‖(weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd ^ n) f -
          linftyIndicator μ F hF_meas‖} := by
  let g_fn : Ω → ℂ := F.indicator fun _ ↦ ((β⁻¹ : ℝ) : ℂ)
  have hg_mem : MemLp g_fn ⊤ μ := by
    refine memLp_top_of_bound (aestronglyMeasurable_const.indicator hF_meas) (β⁻¹)
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ F
    · simp [g_fn, hx, abs_of_pos hβ]
    · simp [g_fn, hx, inv_nonneg.mpr hβ.le]
  intro hpor
  refine not_isSigmaPorous_gammaSetLinfty μ (hg_mem.toLp g_fn) (hpor.subset ?_)
  intro f hf n hn
  rw [mem_gammaSetLpUniv_iff] at hf
  have hf' : ∀ᵐ x ∂μ, ‖g_fn x‖ ≤ ‖f x‖ := by
    filter_upwards [hf, hg_mem.coeFn_toLp] with x hx1 hx2
    rwa [← hx2]
  exact one_le_norm_weightedCompositionLinfty_pow_sub_indicator_of_ae_le μ α hα hα_symm w hw_meas
    hw_pos hw_bdd hF_meas hF0 hβ hdisj hβ_le hf' hn

end Theorem316

/-! ### Section 5: Example 3.17 (lines 609–611) -/

section Example317

/-- The translation $\alpha(t) = t - 1$ on $\mathbb{R}$ as a measurable equivalence
$\mathbb{R} \simeq^{\mathrm{m}} \mathbb{R}$ (Example 3.17, line 610). -/
def realSubOneMeasurableEquiv : ℝ ≃ᵐ ℝ :=
  MeasurableEquiv.addRight (-1 : ℝ)

@[simp]
theorem realSubOneMeasurableEquiv_apply (t : ℝ) :
    realSubOneMeasurableEquiv t = t - 1 := by
  simp [realSubOneMeasurableEquiv, sub_eq_add_neg]

@[simp]
theorem realSubOneMeasurableEquiv_symm_apply (t : ℝ) :
    realSubOneMeasurableEquiv.symm t = t + 1 := by
  simp [realSubOneMeasurableEquiv]

/-- Forward iterates of `realSubOneMeasurableEquiv` subtract `(n : ℝ)`. -/
@[simp]
theorem iterate_realSubOneMeasurableEquiv (n : ℕ) (t : ℝ) :
    (realSubOneMeasurableEquiv^[n]) t = t - (n : ℝ) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', realSubOneMeasurableEquiv_apply, ih]
    push_cast
    ring

/-- Backward iterates of `realSubOneMeasurableEquiv` add `(n : ℝ)`. -/
@[simp]
theorem symm_iterate_realSubOneMeasurableEquiv (n : ℕ) (t : ℝ) :
    (realSubOneMeasurableEquiv.symm^[n]) t = t + (n : ℝ) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', realSubOneMeasurableEquiv_symm_apply, ih]
    push_cast
    ring

/-- **Example 3.17** (line 610): `0 < volume (Set.Icc (0 : ℝ) 1)`. -/
theorem example_3_17_volume_pos :
    0 < volume (Set.Icc (0 : ℝ) 1) := by
  rw [Real.volume_Icc]
  norm_num

/-- **Example 3.17** (line 610): `volume (Set.Icc (0 : ℝ) 1) < ⊤`. -/
theorem example_3_17_volume_lt_top :
    volume (Set.Icc (0 : ℝ) 1) < ⊤ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- **Example 3.17** (line 610): For all $n \ge 2$,
$\alpha^n([0, 1]) \cap [0, 1] = \varnothing$ where $\alpha(t) = t - 1$. -/
theorem example_3_17_disjoint {n : ℕ} (hn : 2 ≤ n) :
    Disjoint ((realSubOneMeasurableEquiv^[n]) '' Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  rw [Set.disjoint_left]
  rintro x ⟨t, ⟨_, ht1⟩, rfl⟩ ⟨hx0, _⟩
  rw [iterate_realSubOneMeasurableEquiv] at hx0
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- **Example 3.17** (lines 610–611): If $w : \mathbb{R} \to (0, \infty)$ is continuous and
satisfies $w(t) \ge 1$ for all $t \ge k > 0$, then there exists $\beta > 0$ such that
$\prod_{j=1}^n w(\alpha^{-j}(t)) \ge \beta$ for all $n \ge 2$ (and indeed all $n \in \mathbb{N}$)
and all $t \in [0, 1]$. -/
theorem example_3_17_exists_lower_bound {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ t : ℝ, 0 < w t) {k : ℝ} (hk : 0 < k) (hw_ge_one : ∀ t ≥ k, 1 ≤ w t) :
    ∃ β > 0, ∀ n ≥ 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      β ≤ compBackwardWeightProd realSubOneMeasurableEquiv w n t := by
  let K : ℕ := Nat.ceil k
  have hne : (Set.Icc (0 : ℝ) k).Nonempty :=
    ⟨0, Set.left_mem_Icc.mpr hk.le⟩
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn hne hw_cont.continuousOn
  let c : ℝ := min (w t₀) 1
  have hc_pos : 0 < c := lt_min (hw_pos t₀) zero_lt_one
  have hc_le_one : c ≤ 1 := min_le_right _ _
  have hc_le_w : ∀ x : ℝ, 0 ≤ x → c ≤ w x := by
    intro x hx
    by_cases hle : x ≤ k
    · exact (min_le_left _ _).trans (ht₀_min ⟨hx, hle⟩)
    · push Not at hle
      exact hc_le_one.trans (hw_ge_one x hle.le)
  refine ⟨c ^ K, pow_pos hc_pos K, fun n _ t ht ↦ ?_⟩
  unfold compBackwardWeightProd
  have hterm_le : ∀ j : ℕ,
      (if j ≤ K then c else 1) ≤ w ((realSubOneMeasurableEquiv.symm^[j]) t) := by
    intro j
    rw [symm_iterate_realSubOneMeasurableEquiv]
    split_ifs with hjK
    · have htj : 0 ≤ t + (j : ℝ) := add_nonneg ht.1 (Nat.cast_nonneg j)
      exact hc_le_w (t + (j : ℝ)) htj
    · push Not at hjK
      have hkj : k ≤ t + (j : ℝ) := by
        have h1 : k ≤ (K : ℝ) := Nat.le_ceil k
        have h2 : (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjK.le
        linarith [ht.1]
      exact hw_ge_one (t + (j : ℝ)) hkj
  have hprod_ge : ∀ s : Finset ℕ,
      ∏ j ∈ s, (if j ≤ K then c else 1) ≤
        ∏ j ∈ s, w ((realSubOneMeasurableEquiv.symm^[j]) t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_nonneg : 0 ≤ if a ≤ K then c else 1 := by split_ifs <;> positivity
      have hs_nonneg : 0 ≤ ∏ j ∈ s, (if j ≤ K then c else 1) :=
        Finset.prod_nonneg fun j _ ↦ by split_ifs <;> positivity
      exact mul_le_mul (hterm_le a) ih hs_nonneg (hw_pos _).le
  have hprod_ite :
      ∏ j ∈ Finset.Icc 1 n, (if j ≤ K then c else 1) =
        c ^ ((Finset.Icc 1 n).filter (· ≤ K)).card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hcard_le : ((Finset.Icc 1 n).filter (· ≤ K)).card ≤ K := by
    have hsub : (Finset.Icc 1 n).filter (· ≤ K) ⊆ Finset.Icc 1 K := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      exact Finset.mem_Icc.mpr ⟨hj.1.1, hj.2⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hpow_le : c ^ K ≤ c ^ ((Finset.Icc 1 n).filter (· ≤ K)).card :=
    pow_le_pow_of_le_one hc_pos.le hc_le_one hcard_le
  exact (hpow_le.trans_eq hprod_ite.symm).trans (hprod_ge (Finset.Icc 1 n))

end Example317

/-! ### Section 6: Theorem 3.18 (lines 615–620) -/

section Theorem318

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If the power iterates `(T ^ n) x` of a continuous linear operator `T` satisfy
`‖(T ^ n) x‖ ≥ c > 0` for all `n ≥ N`, then `x` is not a hypercyclic vector for `T`
(`fun n ↦ T ^ n`). -/
theorem mem_nonHypercyclicVectors_pow_of_eventually_norm_ge
    {𝕜 X : Type*} [SeminormedRing 𝕜] [NormedAddCommGroup X] [Module 𝕜 X]
    {T : X →L[𝕜] X} {x : X} {N : ℕ} {c : ℝ} (hc : 0 < c)
    (h : ∀ n ≥ N, c ≤ ‖(T ^ n) x‖) :
    x ∈ nonHypercyclicVectors (fun n : ℕ ↦ T ^ n) := by
  classical
  rw [mem_nonHypercyclicVectors_iff, isHypercyclicVectorSeq_iff]
  intro hdense
  have hne_zero : ∀ n < N, (T ^ n) x ≠ 0 := by
    intro n hn hzero
    have hsplit : N = (N - n) + n := (Nat.sub_add_cancel hn.le).symm
    have hTN : (T ^ N) x = 0 := by
      rw [hsplit, pow_add]
      change (T ^ (N - n)) ((T ^ n) x) = 0
      rw [hzero, map_zero]
    have hge : c ≤ ‖(T ^ N) x‖ := h N le_rfl
    rw [hTN, norm_zero] at hge
    linarith
  let S : Finset X := (Finset.range N).image (fun n ↦ (T ^ n) x)
  have h0_notMem : (0 : X) ∉ (S : Set X) := by
    simp only [S, Finset.mem_coe, Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro n hn hzero
    exact hne_zero n hn hzero
  let U : Set X := ball (0 : X) c ∩ (S : Set X)ᶜ
  have hU_open : IsOpen U :=
    isOpen_ball.inter S.finite_toSet.isClosed.isOpen_compl
  have hU_ne : U.Nonempty :=
    ⟨0, mem_ball_self hc, h0_notMem⟩
  rcases hdense.inter_open_nonempty U hU_open hU_ne with ⟨_, ⟨⟨hball, hnotS⟩, ⟨n, rfl⟩⟩⟩
  have hn_ge : N ≤ n := by
    by_contra hlt
    push Not at hlt
    apply hnotS
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hlt, rfl⟩)
  rw [mem_ball, dist_zero_right] at hball
  exact not_le_of_gt hball (h n hn_ge)

/-- Norm lower bound from the proof of **Theorem 3.18** (lines 615–620): if $F \subseteq \Omega$ has
$\mu(F) \neq 0$, $\prod_{k=1}^n w(\alpha^{-k}(t)) \ge \beta > 0$ for $n \ge N$ and $t \in F$, and
$|f| \ge \beta^{-1} \chi_F$ almost everywhere, then $\|T_{\alpha, w, \infty}^n f\|_\infty \ge 1$ for
every $n \ge N$. -/
theorem one_le_norm_weightedCompositionLinfty_pow_of_inf_pos_of_ae_le (μ : Measure Ω)
    (α : Ω ≃ᵐ Ω) (hα : QuasiMeasurePreserving α μ μ)
    (hα_symm : QuasiMeasurePreserving α.symm μ μ) (w : Ω → ℝ) (hw_meas : Measurable w)
    (hw_pos : ∀ x, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M)
    {F : Set Ω} (hF0 : μ F ≠ 0) {N : ℕ} {β : ℝ} (hβ : 0 < β)
    (hβ_le : ∀ n ≥ N, ∀ t ∈ F, β ≤ compBackwardWeightProd α w n t)
    {f : Lp ℂ ⊤ μ} (hf : ∀ᵐ x ∂μ, ‖F.indicator (fun _ ↦ ((β⁻¹ : ℝ) : ℂ)) x‖ ≤ ‖f x‖)
    {n : ℕ} (hn : N ≤ n) :
    1 ≤ ‖(weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd ^ n) f‖ := by
  let T := weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd
  rw [Lp.norm_def]
  have h1 : (1 : ℝ≥0∞) ≤ eLpNorm ((T ^ n) f) ⊤ μ := by
    rw [eLpNorm_weightedCompositionLinfty_pow]
    refine one_le_eLpNorm_top_of_ae_on_set ?_ hF0 ?_
    · exact ((Complex.continuous_ofReal.measurable.comp
        (measurable_compBackwardWeightProd α hw_meas n)).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable f)
    · filter_upwards [hf] with x hx hxF
      rw [Set.indicator_of_mem hxF, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hβ.le)] at hx
      have hpos : 0 < compBackwardWeightProd α w n x :=
        compBackwardWeightProd_pos α hw_pos n x
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      calc
        (1 : ℝ) = β * β⁻¹ := (mul_inv_cancel₀ hβ.ne').symm
        _ ≤ compBackwardWeightProd α w n x * ‖f x‖ :=
          mul_le_mul (hβ_le n hn x hxF) hx (inv_nonneg.mpr hβ.le) hpos.le
  have htr := ENNReal.toReal_mono (Lp.eLpNorm_ne_top ((T ^ n) f)) h1
  simpa using htr

/-- **Theorem 3.18** (lines 615–620): If $F \subseteq \Omega$ is a measurable set with
$\mu(F) \neq 0$ and $\prod_{k=1}^n w(\alpha^{-k}(t)) \ge \beta > 0$ for all $n \ge N$ and
$t \in F$, then
$\{f \in L^\infty(\Omega, \mu) : \forall n \ge N, \|T_{\alpha, w, \infty}^n f\|_\infty \ge 1\}$
is not $\sigma$-porous in $L^\infty(\Omega, \mu)$. -/
theorem not_isSigmaPorous_weightedCompositionLinfty_of_inf_pos (μ : Measure Ω)
    (α : Ω ≃ᵐ Ω) (hα : QuasiMeasurePreserving α μ μ)
    (hα_symm : QuasiMeasurePreserving α.symm μ μ) (w : Ω → ℝ) (hw_meas : Measurable w)
    (hw_pos : ∀ x, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M)
    {F : Set Ω} (hF_meas : MeasurableSet F) (hF0 : μ F ≠ 0) {N : ℕ} {β : ℝ} (hβ : 0 < β)
    (hβ_le : ∀ n ≥ N, ∀ t ∈ F, β ≤ compBackwardWeightProd α w n t) :
    ¬ IsSigmaPorous
      {f : Lp ℂ ⊤ μ | ∀ n ≥ N,
        1 ≤ ‖(weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd ^ n) f‖} := by
  let g_fn : Ω → ℂ := F.indicator fun _ ↦ ((β⁻¹ : ℝ) : ℂ)
  have hg_mem : MemLp g_fn ⊤ μ := by
    refine memLp_top_of_bound (aestronglyMeasurable_const.indicator hF_meas) (β⁻¹)
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ F
    · simp [g_fn, hx, abs_of_pos hβ]
    · simp [g_fn, hx, inv_nonneg.mpr hβ.le]
  intro hpor
  refine not_isSigmaPorous_gammaSetLinfty μ (hg_mem.toLp g_fn) (hpor.subset ?_)
  intro f hf n hn
  rw [mem_gammaSetLpUniv_iff] at hf
  have hf' : ∀ᵐ x ∂μ, ‖g_fn x‖ ≤ ‖f x‖ := by
    filter_upwards [hf, hg_mem.coeFn_toLp] with x hx1 hx2
    rwa [← hx2]
  exact one_le_norm_weightedCompositionLinfty_pow_of_inf_pos_of_ae_le μ α hα hα_symm w hw_meas
    hw_pos hw_bdd hF0 hβ hβ_le hf' hn

/-- **Theorem 3.18** (lines 615–620): Under the hypotheses of Theorem 3.18, the set of
non-hypercyclic vectors for $T_{\alpha, w, \infty}$ in $L^\infty(\Omega, \mu)$ is not
$\sigma$-porous. -/
theorem not_isSigmaPorous_nonHypercyclicVectors_single_weightedCompositionLinfty (μ : Measure Ω)
    (α : Ω ≃ᵐ Ω) (hα : QuasiMeasurePreserving α μ μ)
    (hα_symm : QuasiMeasurePreserving α.symm μ μ) (w : Ω → ℝ) (hw_meas : Measurable w)
    (hw_pos : ∀ x, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x, w x ≤ M)
    {F : Set Ω} (hF_meas : MeasurableSet F) (hF0 : μ F ≠ 0) {N : ℕ} {β : ℝ} (hβ : 0 < β)
    (hβ_le : ∀ n ≥ N, ∀ t ∈ F, β ≤ compBackwardWeightProd α w n t) :
    ¬ IsSigmaPorous
      (nonHypercyclicVectors fun n : ℕ ↦
        weightedCompositionLinfty μ α hα hα_symm w hw_meas hw_pos hw_bdd ^ n) := by
  intro hpor
  refine not_isSigmaPorous_weightedCompositionLinfty_of_inf_pos μ α hα hα_symm w hw_meas hw_pos
    hw_bdd hF_meas hF0 hβ hβ_le (hpor.subset ?_)
  intro f hf
  exact mem_nonHypercyclicVectors_pow_of_eventually_norm_ge zero_lt_one hf

end Theorem318

end Papers.arxiv_2301_02908
