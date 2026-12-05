module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diptarka Chakraborty, Sourav Chakraborty,
   Gunjan Kumar, Kuldeep S. Meel, "Approximate Model Counting: Is SAT Oracle More Powerful than
   NP Oracle?", arXiv:2306.10281, https://arxiv.org/abs/2306.10281, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.129. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import Mathlib.Data.Fintype.Fin
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Data Processing, Mutual Information Chain Rules, and Fiberwise Conditional Decomposition

This module formalizes under standard Lean axioms the data-processing inequalities, conditional
and $q$-step mutual information chain rules, binary conditioning bound, and fiberwise conditional
joint-measure decompositions used to analyze adaptive $q$-query model counters.

## Main declarations

- `Papers.arxiv_2306_10281.dataProcessing_comp_right`,
  `Papers.arxiv_2306_10281.dataProcessing_proj_snd`: data processing inequalities for random
  variables.
- `Papers.arxiv_2306_10281.condMutualInfoRVReal_pair_eq_add`,
  `Papers.arxiv_2306_10281.mutualInfoRV_chainRule_fin`,
  `Papers.arxiv_2306_10281.condMutualInfoRVReal_bool_le_log_two`: chain rules for conditional and
  $q$-coordinate mutual information, and the binary conditioning bound.
- `Papers.arxiv_2306_10281.fiberJointMeasure`,
  `Papers.arxiv_2306_10281.fiberJointMeasure_def`,
  `Papers.arxiv_2306_10281.fiberJointMeasure_apply_singleton`,
  `Papers.arxiv_2306_10281.condMutualInfoRVReal_eq_sum_fiber`,
  `Papers.arxiv_2306_10281.condMutualInfoRVReal_le_of_forall_fiber_le`: fiberwise conditional
  joint laws and uniform fiberwise bounds on conditional mutual information.

## Source correspondence

Formalizes Section 2 (`mainfile.tex`, lines 289--352) of Diptarka Chakraborty, Sourav Chakraborty,
Gunjan Kumar, and Kuldeep S. Meel, *Approximate Model Counting: Is SAT Oracle More Powerful than NP
Oracle?* (`arXiv:2306.10281v1`):

- `\label{eq:dataprocessing}` (`mainfile.tex:348-350`):
  `dataProcessing_comp_right`, `dataProcessing_proj_snd`.
- Chain rule and discrete fiberwise conditional mutual information (`mainfile.tex:289-310`):
  `condMutualInfoRVReal_pair_eq_add`, `mutualInfoRV_chainRule_fin`,
  `condMutualInfoRVReal_bool_le_log_two`, `fiberJointMeasure`,
  `condMutualInfoRVReal_eq_sum_fiber`, `condMutualInfoRVReal_le_of_forall_fiber_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2306_10281

/-! ### Private Marginal Helpers -/

section Helpers

variable {X Y : Type*}

private lemma fst_apply_singleton_eq_sum [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) (x : X) : ρ.fst {x} = ∑ y : Y, ρ {(x, y)} := by
  rw [Measure.fst_apply (measurableSet_singleton x), show Prod.fst ⁻¹' ({x} : Set X) =
      ((({x} : Finset X) ×ˢ (Finset.univ : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
    ext ⟨x', y'⟩; simp [eq_comm], ← sum_measure_singleton, Finset.sum_product,
    Finset.sum_singleton]

private lemma snd_apply_singleton_eq_sum [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) (y : Y) : ρ.snd {y} = ∑ x : X, ρ {(x, y)} := by
  rw [Measure.snd_apply (measurableSet_singleton y), show Prod.snd ⁻¹' ({y} : Set Y) =
      (((Finset.univ : Finset X) ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
    ext ⟨x', y'⟩; simp [eq_comm], ← sum_measure_singleton, Finset.sum_product_right,
    Finset.sum_singleton]

private lemma sum_measureReal_singleton_eq_one [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ∑ x : X, μ.real {x} = 1 := by
  rw [show (1 : ℝ) = μ.real Set.univ from probReal_univ.symm, Measure.real,
    show (Set.univ : Set X) = ((Finset.univ : Finset X) : Set X) by simp,
    ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
  rfl

end Helpers

/-! ### 1. Data Processing Inequalities -/

section DataProcessing

variable {Ω X Y : Type*} [MeasurableSpace Ω]
  [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **Data processing inequality** under deterministic post-processing of the second variable:
$(I_P(U; f \circ V))_{\mathbb{R}} \le (I_P(U; V))_{\mathbb{R}}$. -/
theorem dataProcessing_comp_right {Z : Type*} [MeasurableSpace Z]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {f : Y → Z} (hf : Measurable f) :
    (mutualInfoRV U (f ∘ V) P).toReal ≤ (mutualInfoRV U V P).toReal := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  have hle := mutualInfoRV_comp_le (X := U) (Y := V) (P := P) (f := id) (g := f)
    hU hV measurable_id hf
  exact ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype U V P) hle

/-- **Data processing monotonicity** under dropping an extra observation $W$:
$(I_P(U; V))_{\mathbb{R}} \le (I_P(U; (W, V)))_{\mathbb{R}}$. -/
theorem dataProcessing_proj_snd {Z : Type*} [Finite Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    (mutualInfoRV U V P).toReal ≤ (mutualInfoRV U (fun ω ↦ (W ω, V ω)) P).toReal :=
  dataProcessing_comp_right (U := U) (V := fun ω ↦ (W ω, V ω)) (f := Prod.snd)
    hU (hW.prodMk hV) measurable_snd

end DataProcessing

/-! ### 2. Chain Rules and Fiberwise Conditional Mutual Information Bounds -/

section ChainRules

variable {Ω X Y₁ Y₂ Z : Type*} [MeasurableSpace Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y₁] [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
  [Fintype Y₂] [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- **Conditional mutual information chain rule** for a pair $(V_1, V_2)$ conditioned on $W$:
$I_{P,\mathbb{R}}(U; (V_1, V_2) \mid W) =
I_{P,\mathbb{R}}(U; V_1 \mid W) + I_{P,\mathbb{R}}(U; V_2 \mid (W, V_1))$. -/
theorem condMutualInfoRVReal_pair_eq_add {U : Ω → X} {V₁ : Ω → Y₁} {V₂ : Ω → Y₂} {W : Ω → Z}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV₁ : AEMeasurable V₁ P)
    (hV₂ : AEMeasurable V₂ P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal U (fun ω ↦ (V₁ ω, V₂ ω)) W P =
      condMutualInfoRVReal U V₁ W P + condMutualInfoRVReal U V₂ (fun ω ↦ (W ω, V₁ ω)) P := by
  rw [condMutualInfoRVReal_eq_cond_sub hU (hV₁.prodMk hV₂) hW,
    condMutualInfoRVReal_eq_cond_sub hU hV₁ hW,
    condMutualInfoRVReal_eq_cond_sub hU hV₂ (hW.prodMk hV₁)]
  have heq₁ : condEntropyRVReal U (fun ω ↦ (V₁ ω, W ω)) P =
      condEntropyRVReal U (fun ω ↦ (W ω, V₁ ω)) P := by
    change condEntropyRVReal U (MeasurableEquiv.prodComm ∘ fun ω ↦ (W ω, V₁ ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hU (hW.prodMk hV₁)
  let e : ((Y₁ × Y₂) × Z) ≃ᵐ (Y₂ × (Z × Y₁)) :=
    { toFun := fun p ↦ (p.1.2, (p.2, p.1.1))
      invFun := fun p ↦ ((p.2.2, p.1), p.2.1)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      measurable_toFun := (measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
      measurable_invFun := ((measurable_snd.comp measurable_snd).prodMk measurable_fst).prodMk
        (measurable_fst.comp measurable_snd) }
  have heq₂ : condEntropyRVReal U (fun ω ↦ (V₂ ω, (W ω, V₁ ω))) P =
      condEntropyRVReal U (fun ω ↦ ((V₁ ω, V₂ ω), W ω)) P := by
    change condEntropyRVReal U (e ∘ fun ω ↦ ((V₁ ω, V₂ ω), W ω)) P = _
    exact condEntropyRVReal_comp_equiv_right e hU ((hV₁.prodMk hV₂).prodMk hW)
  linarith

/-- **$q$-variable mutual information chain rule** on a dependent finite family over `Fin q`:
$(I_P(U; (W_0, \dots, W_{q-1})))_{\mathbb{R}} =
\sum_{i : \mathrm{Fin}\,q} I_{P,\mathbb{R}}(U; W_i \mid (W_j)_{j < i})$. -/
theorem mutualInfoRV_chainRule_fin {q : ℕ} {α : Fin q → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, DiscreteMeasurableSpace (α i)]
    {U : Ω → X} {W : (i : Fin q) → Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hW : ∀ i, AEMeasurable (W i) P) :
    (mutualInfoRV U (fun ω i ↦ W i ω) P).toReal =
      ∑ i : Fin q,
        condMutualInfoRVReal U (W i)
          (fun ω (j : Fin i.val) ↦ W ⟨j.val, lt_trans j.isLt i.isLt⟩ ω) P := by
  induction q with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU (AEMeasurable.of_eval hW)]
    let c : ∀ i : Fin 0, α i := fun i ↦ Fin.elim0 i
    have hfun : (fun ω (i : Fin 0) ↦ W i ω) = fun _ : Ω ↦ c := by
      funext ω i; exact Fin.elim0 i
    rw [hfun, condEntropyRVReal_const_right c hU, sub_self]
  | succ m ih =>
    let e : (∀ i : Fin (m + 1), α i) ≃ᵐ (∀ j : Fin m, α j.castSucc) × α (Fin.last m) :=
      { toFun := fun f ↦ (fun j ↦ f j.castSucc, f (Fin.last m))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ by
          funext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp
          · simp
        right_inv := fun ⟨g, a⟩ ↦ by
          ext i
          · simp
          · simp
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have hW_all : AEMeasurable (fun ω (i : Fin (m + 1)) ↦ W i ω) P := AEMeasurable.of_eval hW
    have hW_pref : AEMeasurable (fun ω (j : Fin m) ↦ W j.castSucc ω) P :=
      AEMeasurable.of_eval fun j ↦ hW j.castSucc
    have hmi_eq : (mutualInfoRV U (fun ω i ↦ W i ω) P).toReal =
        (mutualInfoRV U (fun ω ↦ (fun j : Fin m ↦ W j.castSucc ω, W (Fin.last m) ω)) P).toReal := by
      rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hW_all,
        toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU (hW_pref.prodMk (hW (Fin.last m)))]
      have hce : condEntropyRVReal U
          (fun ω ↦ (fun j : Fin m ↦ W j.castSucc ω, W (Fin.last m) ω)) P =
          condEntropyRVReal U (fun ω i ↦ W i ω) P := by
        change condEntropyRVReal U (e ∘ fun ω i ↦ W i ω) P = _
        exact condEntropyRVReal_comp_equiv_right e hU hW_all
      rw [hce]
    have hsplit :
        (mutualInfoRV U (fun ω ↦ (fun j : Fin m ↦ W j.castSucc ω, W (Fin.last m) ω)) P).toReal =
        (mutualInfoRV U (fun ω (j : Fin m) ↦ W j.castSucc ω) P).toReal +
          condMutualInfoRVReal U (W (Fin.last m)) (fun ω (j : Fin m) ↦ W j.castSucc ω) P := by
      rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU (hW_pref.prodMk (hW (Fin.last m))),
        toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hW_pref,
        condMutualInfoRVReal_eq_cond_sub hU (hW (Fin.last m)) hW_pref]
      have hswap : condEntropyRVReal U
          (fun ω ↦ (W (Fin.last m) ω, fun j : Fin m ↦ W j.castSucc ω)) P =
          condEntropyRVReal U
          (fun ω ↦ (fun j : Fin m ↦ W j.castSucc ω, W (Fin.last m) ω)) P := by
        change condEntropyRVReal U
          (MeasurableEquiv.prodComm ∘ fun ω ↦ (fun j : Fin m ↦ W j.castSucc ω, W (Fin.last m) ω))
          P = _
        exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hU
          (hW_pref.prodMk (hW (Fin.last m)))
      linarith
    rw [hmi_eq, hsplit, ih (fun j ↦ hW j.castSucc), Fin.sum_univ_castSucc]
    rfl

/-- Conditional mutual information with a Boolean random variable is at most $\log 2$. -/
theorem condMutualInfoRVReal_bool_le_log_two {U : Ω → X} {Y : Ω → Bool} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hY : AEMeasurable Y P)
    (hW : AEMeasurable W P) :
    condMutualInfoRVReal U Y W P ≤ Real.log 2 := by
  rw [condMutualInfoRVReal_comm hU hY hW, condMutualInfoRVReal_eq_cond_sub hY hU hW]
  have h1 : condEntropyRVReal Y W P ≤ shannonEntropyRVReal Y P :=
    condEntropyRVReal_le_shannonEntropyRVReal hY hW
  have h2 : shannonEntropyRVReal Y P ≤ Real.log 2 := by
    rw [shannonEntropyRVReal_def]
    simpa [Fintype.card_bool] using shannonEntropyReal_le_log_card (P.map Y)
  have h3 : 0 ≤ condEntropyRVReal Y (fun ω ↦ (U ω, W ω)) P :=
    condEntropyRVReal_nonneg Y (fun ω ↦ (U ω, W ω)) P
  linarith

end ChainRules

section Fibers

variable {Ω X Y₁ Z : Type*} [MeasurableSpace Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y₁] [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- Conditional joint probability measure of $(U, V)$ on $X \times Y_1$ given the event
$\{W = w\}$ whenever $(W_\# P)(\{w\}) \neq 0$. -/
def fiberJointMeasure (U : Ω → X) (V : Ω → Y₁) (W : Ω → Z) (P : Measure Ω)
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (w : Z) (hw : (P.map W) {w} ≠ 0) : Measure (X × Y₁) :=
  let μ := P.map fun ω ↦ ((U ω, V ω), W ω)
  (PMF.ofFintype (fun z : X × Y₁ ↦ μ {(z, w)} * ((P.map W) {w})⁻¹) (by
    rw [← Finset.sum_mul, ← snd_apply_singleton_eq_sum μ w,
      Measure.snd_map_prodMk₀ (hU.prodMk hV) hW,
      ENNReal.mul_inv_cancel hw (measure_ne_top _ _)])).toMeasure

/-- Definitional unfolding of `fiberJointMeasure`. -/
lemma fiberJointMeasure_def (U : Ω → X) (V : Ω → Y₁) (W : Ω → Z) (P : Measure Ω)
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (w : Z) (hw : (P.map W) {w} ≠ 0) :
    fiberJointMeasure U V W P hU hV hW w hw =
      (PMF.ofFintype (fun z : X × Y₁ ↦
          (P.map fun ω ↦ ((U ω, V ω), W ω)) {(z, w)} * ((P.map W) {w})⁻¹) (by
        rw [← Finset.sum_mul, ← snd_apply_singleton_eq_sum _ w,
          Measure.snd_map_prodMk₀ (hU.prodMk hV) hW,
          ENNReal.mul_inv_cancel hw (measure_ne_top _ _)])).toMeasure := by rfl

/-- `fiberJointMeasure` is a probability measure. -/
instance instIsProbabilityMeasureFiberJointMeasure (U : Ω → X) (V : Ω → Y₁) (W : Ω → Z)
    (P : Measure Ω) [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (w : Z) (hw : (P.map W) {w} ≠ 0) :
    IsProbabilityMeasure (fiberJointMeasure U V W P hU hV hW w hw) := by
  rw [fiberJointMeasure_def]
  infer_instance

/-- Singleton evaluation of `fiberJointMeasure`:
$\rho_w(\{(x, y)\}) = ((U, V, W)_\# P)(\{((x, y), w)\}) \cdot ((W_\# P)(\{w\}))^{-1}$. -/
@[simp, grind =]
theorem fiberJointMeasure_apply_singleton (U : Ω → X) (V : Ω → Y₁) (W : Ω → Z) (P : Measure Ω)
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (w : Z) (hw : (P.map W) {w} ≠ 0) (z : X × Y₁) :
    fiberJointMeasure U V W P hU hV hW w hw {z} =
      (P.map fun ω ↦ ((U ω, V ω), W ω)) {(z, w)} * ((P.map W) {w})⁻¹ := by
  rw [fiberJointMeasure_def, PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z),
    PMF.ofFintype_apply]

private lemma fiberJointMeasure_real_singleton (U : Ω → X) (V : Ω → Y₁) (W : Ω → Z) (P : Measure Ω)
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (w : Z) (hw : (P.map W) {w} ≠ 0) (z : X × Y₁) :
    (fiberJointMeasure U V W P hU hV hW w hw).real {z} =
      (P.map fun ω ↦ ((U ω, V ω), W ω)).real {(z, w)} / (P.map W).real {w} := by
  rw [Measure.real, fiberJointMeasure_apply_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Measure.real, Measure.real, div_eq_mul_inv]

private lemma sum_mul_log_div_eq_mul_sum_negMulLog {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (f : ι → ℝ) :
    (∑ i : ι, f i * Real.log (c / f i)) = c * ∑ i : ι, Real.negMulLog (f i / c) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hfi : f i = 0
  · simp [hfi]
  · rw [Real.negMulLog, Real.log_div hfi hc.ne', Real.log_div hc.ne' hfi]
    have := hc.ne'
    field_simp
    ring

omit [Fintype X] in
private lemma triple_marginal_fst_real {U : Ω → X} {V : Ω → Y₁} {W : Ω → Z}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (x : X) (w : Z) :
    (P.map fun ω ↦ (U ω, W ω)).real {(x, w)} =
      ∑ y : Y₁, (P.map fun ω ↦ ((U ω, V ω), W ω)).real {((x, y), w)} := by
  have h1 : P.map (fun ω ↦ (U ω, W ω)) =
      (P.map fun ω ↦ (V ω, (U ω, W ω))).snd :=
    (Measure.snd_map_prodMk₀ hV (hU.prodMk hW)).symm
  rw [h1, Measure.real, snd_apply_singleton_eq_sum,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hV.prodMk (hU.prodMk hW)) (measurableSet_singleton _),
    Measure.real,
    Measure.map_apply_of_aemeasurable ((hU.prodMk hV).prodMk hW) (measurableSet_singleton _)]
  congr 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
  tauto

omit [Fintype Y₁] in
private lemma triple_marginal_snd_real {U : Ω → X} {V : Ω → Y₁} {W : Ω → Z}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (y : Y₁) (w : Z) :
    (P.map fun ω ↦ (V ω, W ω)).real {(y, w)} =
      ∑ x : X, (P.map fun ω ↦ ((U ω, V ω), W ω)).real {((x, y), w)} := by
  have h1 : P.map (fun ω ↦ (V ω, W ω)) =
      (P.map fun ω ↦ (U ω, (V ω, W ω))).snd :=
    (Measure.snd_map_prodMk₀ hU (hV.prodMk hW)).symm
  rw [h1, Measure.real, snd_apply_singleton_eq_sum,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hU.prodMk (hV.prodMk hW)) (measurableSet_singleton _),
    Measure.real,
    Measure.map_apply_of_aemeasurable ((hU.prodMk hV).prodMk hW) (measurableSet_singleton _)]
  congr 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
  tauto

/-- **Fiberwise decomposition of conditional mutual information**:
$I_{P,\mathbb{R}}(U; V \mid W) = \sum_{w : (W_\# P)(\{w\}) \neq 0}
(W_\# P)_{\mathbb{R}}(\{w\}) \cdot (I(\rho_w))_{\mathbb{R}}$, where $\rho_w$ is
`fiberJointMeasure U V W P hU hV hW w hw`. -/
theorem condMutualInfoRVReal_eq_sum_fiber [Fintype Z] {U : Ω → X} {V : Ω → Y₁} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condMutualInfoRVReal U V W P =
      ∑ w : Z, if hw : (P.map W) {w} ≠ 0 then
        (P.map W).real {w} * (mutualInfo (fiberJointMeasure U V W P hU hV hW w hw)).toReal
      else 0 := by
  set μ := P.map fun ω ↦ ((U ω, V ω), W ω)
  have hUW_snd : (P.map fun ω ↦ (U ω, W ω)).snd = P.map W := Measure.snd_map_prodMk₀ hU hW
  have hVW_snd : (P.map fun ω ↦ (V ω, W ω)).snd = P.map W := Measure.snd_map_prodMk₀ hV hW
  have hμ_snd : μ.snd = P.map W := Measure.snd_map_prodMk₀ (hU.prodMk hV) hW
  rw [condMutualInfoRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
    condEntropyReal_def, condEntropyReal_def, condEntropyReal_def,
    hUW_snd, hVW_snd, hμ_snd, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp_rw [triple_marginal_fst_real hU hV hW, triple_marginal_snd_real hU hV hW]
  by_cases hw : (P.map W) {w} = 0
  · have hzero : ∀ z : X × Y₁, (P.map fun ω ↦ ((U ω, V ω), W ω)).real {(z, w)} = 0 := fun z ↦ by
      have hle : μ {(z, w)} ≤ μ.snd {w} := by
        rw [snd_apply_singleton_eq_sum]
        exact Finset.single_le_sum (f := fun z' ↦ μ {(z', w)}) (fun _ _ ↦ zero_le)
          (Finset.mem_univ z)
      have h0 : μ {(z, w)} = 0 := le_antisymm (hle.trans_eq (hμ_snd ▸ hw)) zero_le
      simp [Measure.real, μ, h0]
    have hw_real : (P.map W).real {w} = 0 := by simp [Measure.real, hw]
    simp [hw, hw_real, hzero]
  · rw [dite_eq_left hw]
    have hw_pos : 0 < (P.map W).real {w} := ENNReal.toReal_pos hw (measure_ne_top _ _)
    set q := fiberJointMeasure U V W P hU hV hW w hw with hq
    have hq_fst : ∀ x : X, q.fst.real {x} =
        (∑ y : Y₁, μ.real {((x, y), w)}) / (P.map W).real {w} := fun x ↦ by
      rw [Measure.real, fst_apply_singleton_eq_sum,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ ↦ fiberJointMeasure_real_singleton U V W P hU hV hW w hw
        (x, y)
    have hq_snd : ∀ y : Y₁, q.snd.real {y} =
        (∑ x : X, μ.real {((x, y), w)}) / (P.map W).real {w} := fun y ↦ by
      rw [Measure.real, snd_apply_singleton_eq_sum,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ ↦ fiberJointMeasure_real_singleton U V W P hU hV hW w hw
        (x, y)
    rw [toReal_mutualInfo_eq q, shannonEntropyReal_def, shannonEntropyReal_def,
      shannonEntropyReal_def]
    simp_rw [hq_fst, hq_snd, hq, fiberJointMeasure_real_singleton U V W P hU hV hW w hw]
    rw [sum_mul_log_div_eq_mul_sum_negMulLog hw_pos (fun x : X ↦ ∑ y : Y₁, μ.real {((x, y), w)}),
      sum_mul_log_div_eq_mul_sum_negMulLog hw_pos (fun y : Y₁ ↦ ∑ x : X, μ.real {((x, y), w)}),
      sum_mul_log_div_eq_mul_sum_negMulLog hw_pos (fun z : X × Y₁ ↦ μ.real {(z, w)})]
    ring

/-- **Uniform fiberwise upper bound on conditional mutual information**: if $B \ge 0$ and every
non-null fiber $w$ satisfies $(I(\rho_w))_{\mathbb{R}} \le B$, then
$I_{P,\mathbb{R}}(U; V \mid W) \le B$. -/
theorem condMutualInfoRVReal_le_of_forall_fiber_le [Fintype Z] {U : Ω → X} {V : Ω → Y₁}
    {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (w : Z) (hw : (P.map W) {w} ≠ 0),
      (mutualInfo (fiberJointMeasure U V W P hU hV hW w hw)).toReal ≤ B) :
    condMutualInfoRVReal U V W P ≤ B := by
  rw [condMutualInfoRVReal_eq_sum_fiber hU hV hW]
  calc ∑ w : Z, (if hw : (P.map W) {w} ≠ 0 then
          (P.map W).real {w} * (mutualInfo (fiberJointMeasure U V W P hU hV hW w hw)).toReal
        else 0)
      ≤ ∑ w : Z, (P.map W).real {w} * B := Finset.sum_le_sum fun w _ ↦ by
        split_ifs with hw
        · exact mul_le_mul_of_nonneg_left (hB w hw) measureReal_nonneg
        · exact mul_nonneg measureReal_nonneg hB0
    _ = (∑ w : Z, (P.map W).real {w}) * B := (Finset.sum_mul ..).symm
    _ = B := by rw [sum_measureReal_singleton_eq_one (P.map W), one_mul]

end Fibers

end Papers.arxiv_2306_10281

end
