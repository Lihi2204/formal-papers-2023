module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Minimum Weight
   Random Graphs with Edge Constraints", arXiv:2301.04800, https://arxiv.org/abs/2301.04800.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance

import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Moments.Basic

/-!
# Pivotal-Edge Variance Bounds and Concentration Inequalities

This module develops shared variance and concentration tools for minimum-weight functionals of
independent random variables:

1. **One-sided Efron--Stein inequality on `Measure.pi`**: upper-bounding the variance of a
   square-integrable measurable function of independent coordinates by the sum of mean squared
   positive increments when resampling each coordinate independently.
2. **Minimum-of-sums functional `minWeightSum` and measurable minimizer `argMinWeightSum`**: for a
   nonempty finite family `𝒮` of finite index sets, the minimum coordinate sum over `S ∈ 𝒮` and a
   canonically chosen measurable minimizing set `argMinWeightSum 𝒮 h𝒮 x ∈ 𝒮`.
3. **Kesten--Efron--Stein pivotal-edge variance bound**: for independent nonnegative
   square-integrable weights `w`, the variance of `minWeightSum 𝒮 h𝒮 (fun i ↦ w i ω)` is bounded by
   the second-moment bound times the expected cardinality of `argMinWeightSum`, and hence by `M * N`
   when every `S ∈ 𝒮` has cardinality at most `N`.
4. **Multiplicative upper-tail Chernoff bound**: for independent `[0, 1]`-valued random variables
   with means bounded by `μ₂` and `0 < ε < 1 / 2`, the upper tail above `(card ι) * μ₂ * (1 + ε)`
   is bounded by `exp (-(ε ^ 2 / 4) * (card ι) * μ₂)`.
5. **Variance of a sum**: `Var(X + Y) ≤ 2 * (Var(X) + Var(Y))` for square-integrable `X, Y`.

## Main declarations

- `Papers.arxiv_2301_04800.variance_le_sum_integral_posPart_update_sub_pi`: one-sided Efron--Stein
  inequality on `Measure.pi`.
- `Papers.arxiv_2301_04800.minWeightSum`, `Papers.arxiv_2301_04800.minWeightSum_def`,
  `Papers.arxiv_2301_04800.minWeightSum_le`, `Papers.arxiv_2301_04800.le_minWeightSum_iff`,
  `Papers.arxiv_2301_04800.exists_mem_minWeightSum_eq`,
  `Papers.arxiv_2301_04800.minWeightSum_nonneg`, `Papers.arxiv_2301_04800.minWeightSum_mono`,
  `Papers.arxiv_2301_04800.continuous_minWeightSum`,
  `Papers.arxiv_2301_04800.measurable_minWeightSum`: minimum-of-sums functional and its order,
  continuity, and measurability API.
- `Papers.arxiv_2301_04800.argMinWeightSum`, `Papers.arxiv_2301_04800.argMinWeightSum_mem`,
  `Papers.arxiv_2301_04800.sum_argMinWeightSum_eq_minWeightSum`,
  `Papers.arxiv_2301_04800.argMinWeightSum_card_le`,
  `Papers.arxiv_2301_04800.measurableSet_argMinWeightSum_eq`,
  `Papers.arxiv_2301_04800.measurableSet_mem_argMinWeightSum`,
  `Papers.arxiv_2301_04800.measurable_card_argMinWeightSum`: canonical measurable minimizer
  selection.
- `Papers.arxiv_2301_04800.variance_minWeightSum_pi_le`,
  `Papers.arxiv_2301_04800.variance_minWeightSum_le_of_iIndepFun`,
  `Papers.arxiv_2301_04800.variance_minWeightSum_le_card`: pivotal-edge variance bounds for
  `minWeightSum`.
- `Papers.arxiv_2301_04800.measureReal_sum_ge_mul_one_add_le_exp_of_iIndepFun`,
  `Papers.arxiv_2301_04800.measureReal_sum_gt_mul_one_add_le_exp_of_iIndepFun`: upper-tail
  Chernoff bounds for independent `[0, 1]`-valued sums.
- `Papers.arxiv_2301_04800.variance_add_le_two_mul`: elementary sum-of-variances bound.

## Source correspondence

- `main.tex`:
  - Equation `\label{std_dev_up}`:
    `Papers.arxiv_2301_04800.measureReal_sum_ge_mul_one_add_le_exp_of_iIndepFun`,
    `Papers.arxiv_2301_04800.measureReal_sum_gt_mul_one_add_le_exp_of_iIndepFun`.
  - Pivotal-edge variance argument (Section `\label{sec_mst}` and Section `\label{sec_cons_path}`):
    `Papers.arxiv_2301_04800.variance_le_sum_integral_posPart_update_sub_pi`,
    `Papers.arxiv_2301_04800.variance_minWeightSum_pi_le`,
    `Papers.arxiv_2301_04800.variance_minWeightSum_le_of_iIndepFun`,
    `Papers.arxiv_2301_04800.variance_minWeightSum_le_card`.
  - Equation `\label{var_xy}`: `Papers.arxiv_2301_04800.variance_add_le_two_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_04800

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### 1. One-Sided Efron--Stein Inequality on `Measure.pi` -/

section OneSidedEfronStein

private lemma max_sub_zero_sq_le_sq (a : ℝ) : (max a 0) ^ 2 ≤ a ^ 2 := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _

private lemma integrable_posPart_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} (hg : MemLp g 2 μ) : Integrable (fun x ↦ (max (g x) 0) ^ 2) μ := by
  have hsq : Integrable (fun x ↦ (g x) ^ 2) μ := by simpa using hg.integrable_sq
  exact hsq.mono' ((hg.aestronglyMeasurable.sup aestronglyMeasurable_const).pow 2)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg (max (g x) 0))]
      exact max_sub_zero_sq_le_sq _)

private lemma variance_eq_integral_posPart_swap_sq {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {g : α → ℝ} (hg : MemLp g 2 ν) :
    variance g ν = ∫ x, ∫ y, (max (g y - g x) 0) ^ 2 ∂ν ∂ν := by
  have hprod := TauCeti.integral_norm_sub_sq_prod hg
  simp only [probReal_univ, one_mul, Real.norm_eq_abs, sq_abs] at hprod
  have hvar : variance g ν = ∫ x, (g x) ^ 2 ∂ν - (∫ x, g x ∂ν) ^ 2 := by
    rw [variance_eq_sub hg]; rfl
  have hpos_int : Integrable (fun z : α × α ↦ (max (g z.2 - g z.1) 0) ^ 2) (ν.prod ν) :=
    integrable_posPart_sq ((hg.comp_snd ν).sub (hg.comp_fst ν))
  have hpos_swap : Integrable (fun z : α × α ↦ (max (g z.1 - g z.2) 0) ^ 2) (ν.prod ν) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hpos_int
  have hswap : ∫ z : α × α, (max (g z.1 - g z.2) 0) ^ 2 ∂(ν.prod ν) =
      ∫ z : α × α, (max (g z.2 - g z.1) 0) ^ 2 ∂(ν.prod ν) :=
    Measure.measurePreserving_swap.integral_comp' (f := MeasurableEquiv.prodComm)
      (fun z ↦ (max (g z.2 - g z.1) 0) ^ 2)
  have hsplit : ∀ a b : ℝ, (a - b) ^ 2 = (max (b - a) 0) ^ 2 + (max (a - b) 0) ^ 2 := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  have h2 : 2 * variance g ν = 2 * ∫ z : α × α, (max (g z.2 - g z.1) 0) ^ 2 ∂(ν.prod ν) := by
    rw [hvar, ← hprod]
    simp_rw [hsplit]
    rw [integral_add hpos_int hpos_swap, hswap]; ring
  rw [← integral_prod _ hpos_int]
  linarith

/-- **One-sided Efron--Stein inequality on `Measure.pi`**: for a square-integrable measurable
function `f` of finitely many independent coordinates with coordinate laws `μ`, the variance of `f`
is bounded above by the sum over coordinates `i` of the expected squared positive increment
`(max (f (Function.update x i y) - f x) 0) ^ 2` when coordinate `i` is independently resampled from
`μ i`. -/
theorem variance_le_sum_integral_posPart_update_sub_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 (Measure.pi μ)) :
    variance f (Measure.pi μ) ≤
      ∑ i : ι, ∫ x, ∫ y, (max (f (Function.update x i y) - f x) 0) ^ 2 ∂(μ i) ∂Measure.pi μ := by
  set P := Measure.pi μ
  have hcoord_int : ∀ i : ι, Integrable
      (fun x ↦ ∫ y, (max (f (Function.update x i y) - f x) 0) ^ 2 ∂(μ i)) P := fun i ↦ by
    have hmp := TauCeti.measurePreserving_update_prod_pi μ i
    exact (integrable_posPart_sq
      ((hf2.comp_measurePreserving hmp).sub (hf2.comp_fst (μ i)))).integral_prod_left
  have hvar_ae : ∀ i : ι, ∀ᵐ x ∂P,
      evariance (fun y ↦ f (Function.update x i y)) (μ i) =
        ENNReal.ofReal (∫ y₁, ∫ y₂,
          (max (f (Function.update x i y₂) - f (Function.update x i y₁)) 0) ^ 2 ∂(μ i) ∂(μ i)) :=
    fun i ↦ (TauCeti.ae_memLp_pi_update μ i hf2).mono fun x hx ↦ by
      rw [← variance_eq_integral_posPart_swap_sq hx, hx.ofReal_variance_eq]
  have hinner_int : ∀ i : ι, Integrable (fun x ↦ ∫ y₁, ∫ y₂,
      (max (f (Function.update x i y₂) - f (Function.update x i y₁)) 0) ^ 2 ∂(μ i) ∂(μ i)) P :=
    fun i ↦ ((TauCeti.measurePreserving_update_prod_pi μ i).integrable_comp_of_integrable
      (hcoord_int i)).integral_prod_left.congr (ae_of_all _ fun _ ↦ by
        simp only [Function.comp_apply, Function.update_idem])
  have hfin : ∀ i : ι, ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂P ≠ ∞ :=
    fun i ↦ by
      rw [lintegral_congr_ae (hvar_ae i)]
      exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦
        integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).mp
          (hinner_int i).hasFiniteIntegral).ne
  have hcoord_eq : ∀ i : ι,
      (∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂P).toReal =
        ∫ x, ∫ y, (max (f (Function.update x i y) - f x) 0) ^ 2 ∂(μ i) ∂P := fun i ↦ by
    rw [lintegral_congr_ae (hvar_ae i), ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (hinner_int i).aestronglyMeasurable]
    simpa only [Function.update_idem] using TauCeti.integral_integral_update_pi μ i (hcoord_int i)
  calc variance f P = (evariance f P).toReal := rfl
    _ ≤ (∑ i : ι, ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂P).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ hfin i)
          (TauCeti.Probability.efronStein μ hf hf2)
    _ = ∑ i : ι, (∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂P).toReal :=
        ENNReal.toReal_sum fun i _ ↦ hfin i
    _ = ∑ i : ι, ∫ x, ∫ y, (max (f (Function.update x i y) - f x) 0) ^ 2 ∂(μ i) ∂P :=
        Finset.sum_congr rfl fun i _ ↦ hcoord_eq i

end OneSidedEfronStein

/-! ### 2. Minimum-of-Sums Functional and Canonical Measurable Minimizer -/

section MinWeightSum

variable {ι : Type*}

/-- The minimum over a nonempty finite family `𝒮` of finite index sets of the coordinate sum
`∑ i ∈ S, x i`. -/
noncomputable def minWeightSum (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty) (x : ι → ℝ) : ℝ :=
  (𝒮.image fun S ↦ ∑ i ∈ S, x i).min' (h𝒮.image _)

/-- Definitional expansion of `minWeightSum`. -/
theorem minWeightSum_def (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty) (x : ι → ℝ) :
    minWeightSum 𝒮 h𝒮 x = (𝒮.image fun S ↦ ∑ i ∈ S, x i).min' (h𝒮.image _) := by
  rfl

/-- `minWeightSum 𝒮 h𝒮 x` is at most `∑ i ∈ S, x i` for every `S ∈ 𝒮`. -/
theorem minWeightSum_le {𝒮 : Finset (Finset ι)} (h𝒮 : 𝒮.Nonempty) {S : Finset ι}
    (hS : S ∈ 𝒮) (x : ι → ℝ) :
    minWeightSum 𝒮 h𝒮 x ≤ ∑ i ∈ S, x i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hS)

/-- Characterization of lower bounds on `minWeightSum`: `c ≤ minWeightSum 𝒮 h𝒮 x` if and only if
`c ≤ ∑ i ∈ S, x i` for every `S ∈ 𝒮`. -/
@[simp, grind =]
theorem le_minWeightSum_iff {𝒮 : Finset (Finset ι)} (h𝒮 : 𝒮.Nonempty) {c : ℝ} {x : ι → ℝ} :
    c ≤ minWeightSum 𝒮 h𝒮 x ↔ ∀ S ∈ 𝒮, c ≤ ∑ i ∈ S, x i := by
  simp only [minWeightSum_def, Finset.le_min'_iff, Finset.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

/-- There exists a member `S ∈ 𝒮` achieving `∑ i ∈ S, x i = minWeightSum 𝒮 h𝒮 x`. -/
theorem exists_mem_minWeightSum_eq (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty) (x : ι → ℝ) :
    ∃ S ∈ 𝒮, ∑ i ∈ S, x i = minWeightSum 𝒮 h𝒮 x := by
  rw [minWeightSum_def]
  have hmem := Finset.min'_mem (𝒮.image fun S ↦ ∑ i ∈ S, x i) (h𝒮.image _)
  simpa only [Finset.mem_image] using hmem

/-- `minWeightSum 𝒮 h𝒮 x` is nonnegative whenever all coordinates of `x` are nonnegative. -/
theorem minWeightSum_nonneg (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    0 ≤ minWeightSum 𝒮 h𝒮 x :=
  (le_minWeightSum_iff h𝒮).mpr fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ hx i

/-- `minWeightSum 𝒮 h𝒮` is monotone with respect to the pointwise order on `ι → ℝ`. -/
theorem minWeightSum_mono (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty) {x y : ι → ℝ}
    (hxy : ∀ i, x i ≤ y i) :
    minWeightSum 𝒮 h𝒮 x ≤ minWeightSum 𝒮 h𝒮 y :=
  (le_minWeightSum_iff h𝒮).mpr fun _ hS ↦
    (minWeightSum_le h𝒮 hS x).trans (Finset.sum_le_sum fun i _ ↦ hxy i)

private lemma minWeightSum_insert_of_nonempty [DecidableEq ι] {S : Finset ι}
    {𝒮' : Finset (Finset ι)} (h𝒮' : 𝒮'.Nonempty) (hne : (insert S 𝒮').Nonempty) :
    minWeightSum (insert S 𝒮') hne =
      fun x ↦ min (∑ i ∈ S, x i) (minWeightSum 𝒮' h𝒮' x) := by
  funext x
  apply le_antisymm
  · exact le_min (minWeightSum_le hne (Finset.mem_insert_self S 𝒮') x)
      ((le_minWeightSum_iff h𝒮').mpr fun T hT ↦
        minWeightSum_le hne (Finset.mem_insert_of_mem hT) x)
  · exact (le_minWeightSum_iff hne).mpr fun T hT ↦ by
      rcases Finset.mem_insert.mp hT with rfl | hT'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (minWeightSum_le h𝒮' hT' x)

private lemma minWeightSum_insert_of_not_nonempty [DecidableEq ι] {S : Finset ι}
    {𝒮' : Finset (Finset ι)} (h𝒮' : ¬𝒮'.Nonempty) (hne : (insert S 𝒮').Nonempty) :
    minWeightSum (insert S 𝒮') hne = fun x ↦ ∑ i ∈ S, x i := by
  have hEmpty : 𝒮' = ∅ := Finset.not_nonempty_iff_eq_empty.mp h𝒮'
  funext x
  apply le_antisymm
  · exact minWeightSum_le hne (Finset.mem_insert_self S 𝒮') x
  · exact (le_minWeightSum_iff hne).mpr fun T hT ↦ by
      rcases Finset.mem_insert.mp hT with rfl | hT'
      · exact le_rfl
      · rw [hEmpty] at hT'; exact (Finset.notMem_empty T hT').elim

private lemma continuous_sum_apply (S : Finset ι) :
    Continuous (fun x : ι → ℝ ↦ ∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_apply a).add ih

/-- `minWeightSum 𝒮 h𝒮` is continuous on `ι → ℝ` (with the product topology). -/
theorem continuous_minWeightSum (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty) :
    Continuous (minWeightSum 𝒮 h𝒮) := by
  classical
  induction 𝒮 using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty h𝒮).elim
  | @insert S 𝒮' _ ih =>
    by_cases h𝒮' : 𝒮'.Nonempty
    · rw [minWeightSum_insert_of_nonempty h𝒮' h𝒮]
      exact (continuous_sum_apply S).min (ih h𝒮')
    · rw [minWeightSum_insert_of_not_nonempty h𝒮' h𝒮]
      exact continuous_sum_apply S

/-- `minWeightSum 𝒮 h𝒮` is measurable on `ι → ℝ`. -/
theorem measurable_minWeightSum (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty) :
    Measurable (minWeightSum 𝒮 h𝒮) := by
  classical
  induction 𝒮 using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty h𝒮).elim
  | @insert S 𝒮' _ ih =>
    by_cases h𝒮' : 𝒮'.Nonempty
    · rw [minWeightSum_insert_of_nonempty h𝒮' h𝒮]
      exact (Finset.measurable_sum S fun i _ ↦ measurable_pi_apply i).min (ih h𝒮')
    · rw [minWeightSum_insert_of_not_nonempty h𝒮' h𝒮]
      exact Finset.measurable_sum S fun i _ ↦ measurable_pi_apply i

private noncomputable def firstMinimizer (L : List (Finset ι)) (val : ℝ) (x : ι → ℝ)
    (default : Finset ι) : Finset ι :=
  match L with
  | [] => default
  | S :: rest =>
    by
      classical
      exact if ∑ i ∈ S, x i = val then S else firstMinimizer rest val x default

private lemma firstMinimizer_spec (L : List (Finset ι)) (val : ℝ) (x : ι → ℝ)
    (default : Finset ι) (hmem : ∃ S ∈ L, ∑ i ∈ S, x i = val) :
    firstMinimizer L val x default ∈ L ∧ ∑ i ∈ firstMinimizer L val x default, x i = val := by
  induction L with
  | nil => simp at hmem
  | cons S rest ih =>
    classical
    simp only [firstMinimizer]
    split_ifs with hS
    · exact ⟨List.mem_cons_self, hS⟩
    · have hrest : ∃ T ∈ rest, ∑ i ∈ T, x i = val := by
        obtain ⟨T, hT, hTeq⟩ := hmem
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact (hS hTeq).elim
        · exact ⟨T, hT', hTeq⟩
      obtain ⟨h1, h2⟩ := ih hrest
      exact ⟨List.mem_cons_of_mem S h1, h2⟩

private lemma measurableSet_firstMinimizer_eq (L : List (Finset ι)) (f : (ι → ℝ) → ℝ)
    (hf : Measurable f) (default T : Finset ι) :
    MeasurableSet {x : ι → ℝ | firstMinimizer L (f x) x default = T} := by
  induction L with
  | nil =>
    simp only [firstMinimizer]
    by_cases h : default = T
    · simp [h]
    · simp [h]
  | cons S rest ih =>
    classical
    have hS_meas : MeasurableSet {x : ι → ℝ | ∑ i ∈ S, x i = f x} :=
      measurableSet_eq_fun (Finset.measurable_sum S fun i _ ↦ measurable_pi_apply i) hf
    have hEq : {x : ι → ℝ | firstMinimizer (S :: rest) (f x) x default = T} =
        ({x : ι → ℝ | ∑ i ∈ S, x i = f x} ∩ {x : ι → ℝ | S = T}) ∪
          ({x : ι → ℝ | ∑ i ∈ S, x i = f x}ᶜ ∩
            {x : ι → ℝ | firstMinimizer rest (f x) x default = T}) := by
      ext x
      simp only [firstMinimizer, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff]
      split_ifs with h <;> simp [h]
    rw [hEq]
    refine (hS_meas.inter ?_).union (hS_meas.compl.inter ih)
    by_cases hST : S = T
    · simp [hST]
    · simp [hST]

/-- Canonical measurable minimizer of `∑ i ∈ S, x i` over `S ∈ 𝒮`, selected deterministically as
the first minimizing set in `𝒮.toList`. -/
noncomputable def argMinWeightSum (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty)
    (x : ι → ℝ) : Finset ι :=
  firstMinimizer 𝒮.toList (minWeightSum 𝒮 h𝒮 x) x h𝒮.choose

/-- `argMinWeightSum 𝒮 h𝒮 x` always belongs to `𝒮`. -/
theorem argMinWeightSum_mem (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty) (x : ι → ℝ) :
    argMinWeightSum 𝒮 h𝒮 x ∈ 𝒮 := by
  obtain ⟨S, hS, hSeq⟩ := exists_mem_minWeightSum_eq 𝒮 h𝒮 x
  have h := (firstMinimizer_spec 𝒮.toList (minWeightSum 𝒮 h𝒮 x) x h𝒮.choose
    ⟨S, Finset.mem_toList.mpr hS, hSeq⟩).1
  exact Finset.mem_toList.mp h

/-- The coordinate sum over `argMinWeightSum 𝒮 h𝒮 x` equals `minWeightSum 𝒮 h𝒮 x`. -/
@[simp, grind =]
theorem sum_argMinWeightSum_eq_minWeightSum (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty)
    (x : ι → ℝ) :
    ∑ i ∈ argMinWeightSum 𝒮 h𝒮 x, x i = minWeightSum 𝒮 h𝒮 x := by
  obtain ⟨S, hS, hSeq⟩ := exists_mem_minWeightSum_eq 𝒮 h𝒮 x
  exact (firstMinimizer_spec 𝒮.toList (minWeightSum 𝒮 h𝒮 x) x h𝒮.choose
    ⟨S, Finset.mem_toList.mpr hS, hSeq⟩).2

/-- If every set `S ∈ 𝒮` has cardinality at most `N`, then so does `argMinWeightSum 𝒮 h𝒮 x`. -/
theorem argMinWeightSum_card_le {𝒮 : Finset (Finset ι)} (h𝒮 : 𝒮.Nonempty) {N : ℕ}
    (hN : ∀ S ∈ 𝒮, S.card ≤ N) (x : ι → ℝ) :
    (argMinWeightSum 𝒮 h𝒮 x).card ≤ N :=
  hN _ (argMinWeightSum_mem 𝒮 h𝒮 x)

/-- For any `S : Finset ι`, the fiber `{x | argMinWeightSum 𝒮 h𝒮 x = S}` is measurable. -/
theorem measurableSet_argMinWeightSum_eq (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty)
    (S : Finset ι) :
    MeasurableSet {x : ι → ℝ | argMinWeightSum 𝒮 h𝒮 x = S} :=
  measurableSet_firstMinimizer_eq 𝒮.toList (minWeightSum 𝒮 h𝒮)
    (measurable_minWeightSum 𝒮 h𝒮) h𝒮.choose S

/-- For any coordinate `i : ι`, the pivotal event `{x | i ∈ argMinWeightSum 𝒮 h𝒮 x}` is
measurable. -/
theorem measurableSet_mem_argMinWeightSum (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty) (i : ι) :
    MeasurableSet {x : ι → ℝ | i ∈ argMinWeightSum 𝒮 h𝒮 x} := by
  classical
  have hEq : {x : ι → ℝ | i ∈ argMinWeightSum 𝒮 h𝒮 x} =
      ⋃ S ∈ 𝒮.filter (fun S ↦ i ∈ S), {x : ι → ℝ | argMinWeightSum 𝒮 h𝒮 x = S} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · intro hi
      exact ⟨argMinWeightSum 𝒮 h𝒮 x, ⟨argMinWeightSum_mem 𝒮 h𝒮 x, hi⟩, rfl⟩
    · rintro ⟨S, ⟨_, hi⟩, hEq⟩
      rwa [hEq]
  rw [hEq]
  exact Finset.measurableSet_biUnion _ fun S _ ↦ measurableSet_argMinWeightSum_eq 𝒮 h𝒮 S

/-- The cardinality of the canonical minimizer `argMinWeightSum 𝒮 h𝒮 x` (cast to `ℝ`) is a
measurable function of `x : ι → ℝ`. -/
theorem measurable_card_argMinWeightSum (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty) :
    Measurable (fun x : ι → ℝ ↦ ((argMinWeightSum 𝒮 h𝒮 x).card : ℝ)) := by
  classical
  have hEq : (fun x : ι → ℝ ↦ ((argMinWeightSum 𝒮 h𝒮 x).card : ℝ)) =
      fun x ↦ ∑ S ∈ 𝒮,
        {y : ι → ℝ | argMinWeightSum 𝒮 h𝒮 y = S}.indicator (fun _ ↦ (S.card : ℝ)) x := by
    funext x
    rw [Finset.sum_eq_single (argMinWeightSum 𝒮 h𝒮 x)]
    · simp [Set.indicator_of_mem]
    · intro S _ hne
      exact Set.indicator_of_notMem (by simp [Ne.symm hne]) _
    · intro hnot
      exact (hnot (argMinWeightSum_mem 𝒮 h𝒮 x)).elim
  rw [hEq]
  exact Finset.measurable_sum 𝒮 fun S _ ↦
    measurable_const.indicator (measurableSet_argMinWeightSum_eq 𝒮 h𝒮 S)

end MinWeightSum

/-! ### 3. Kesten--Efron--Stein Variance Bound for `minWeightSum` -/

section PivotalVariance

private lemma posPart_minWeightSum_update_sub_le {ι : Type*} [DecidableEq ι]
    (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty) (x : ι → ℝ) (i : ι) (y : ℝ)
    (hx : 0 ≤ x i) (hy : 0 ≤ y) :
    max (minWeightSum 𝒮 h𝒮 (Function.update x i y) - minWeightSum 𝒮 h𝒮 x) 0 ≤
      {z : ι → ℝ | i ∈ argMinWeightSum 𝒮 h𝒮 z}.indicator (fun _ ↦ y) x := by
  set S := argMinWeightSum 𝒮 h𝒮 x
  have hS_mem : S ∈ 𝒮 := argMinWeightSum_mem 𝒮 h𝒮 x
  have hS_sum : ∑ j ∈ S, x j = minWeightSum 𝒮 h𝒮 x :=
    sum_argMinWeightSum_eq_minWeightSum 𝒮 h𝒮 x
  have hle : minWeightSum 𝒮 h𝒮 (Function.update x i y) ≤ ∑ j ∈ S, Function.update x i y j :=
    minWeightSum_le h𝒮 hS_mem _
  by_cases hi : i ∈ S
  · have hsum_upd : ∑ j ∈ S, Function.update x i y j = (∑ j ∈ S, x j) + (y - x i) := by
      rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi,
        Function.update_self]
      have herase : ∑ j ∈ S.erase i, Function.update x i y j = ∑ j ∈ S.erase i, x j :=
        Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [herase]; ring
    have hxA : x ∈ {z : ι → ℝ | i ∈ argMinWeightSum 𝒮 h𝒮 z} := hi
    rw [Set.indicator_of_mem hxA]
    exact max_le (by linarith) hy
  · have hsum_upd : ∑ j ∈ S, Function.update x i y j = ∑ j ∈ S, x j :=
      Finset.sum_congr rfl fun j hj ↦
        Function.update_of_ne (fun hji ↦ hi (by rwa [← hji])) _ _
    have hxA : x ∉ {z : ι → ℝ | i ∈ argMinWeightSum 𝒮 h𝒮 z} := hi
    rw [Set.indicator_of_notMem hxA]
    exact max_le (by linarith) le_rfl

private lemma memLp_minWeightSum_pi {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ2 : ∀ i, MemLp id 2 (μ i))
    (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty) :
    MemLp (minWeightSum 𝒮 h𝒮) 2 (Measure.pi μ) := by
  classical
  have hcoord : ∀ i : ι, MemLp (fun x : ι → ℝ ↦ |x i|) 2 (Measure.pi μ) := fun i ↦
    ((hμ2 i).comp_measurePreserving (measurePreserving_eval μ i)).abs
  have hbound : MemLp (fun x : ι → ℝ ↦ ∑ i : ι, |x i|) 2 (Measure.pi μ) := by
    have hsum := memLp_finsetSum' (Finset.univ : Finset ι) fun i _ ↦ hcoord i
    convert hsum using 1
    ext x
    simp only [Finset.sum_apply]
  refine hbound.mono (measurable_minWeightSum 𝒮 h𝒮).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  obtain ⟨S, _, hSeq⟩ := exists_mem_minWeightSum_eq 𝒮 h𝒮 x
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), ← hSeq]
  calc |∑ i ∈ S, x i| ≤ ∑ i ∈ S, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, |x i| :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _

/-- **Kesten--Efron--Stein variance bound on `Measure.pi`**: for independent nonnegative
square-integrable coordinate laws `μ` and a nonempty finite family `𝒮` of index sets, the variance
of `minWeightSum 𝒮 h𝒮` is bounded above by the sum over `i` of `(∫ y, y ^ 2 ∂μ i)` times the
probability that `i` belongs to `argMinWeightSum 𝒮 h𝒮`. -/
theorem variance_minWeightSum_pi_le {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ0 : ∀ i, ∀ᵐ y ∂μ i, 0 ≤ y) (hμ2 : ∀ i, MemLp id 2 (μ i))
    (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty) :
    variance (minWeightSum 𝒮 h𝒮) (Measure.pi μ) ≤
      ∑ i : ι, (∫ y, y ^ 2 ∂μ i) * (Measure.pi μ).real {x | i ∈ argMinWeightSum 𝒮 h𝒮 x} := by
  classical
  set P := Measure.pi μ
  have hf : Measurable (minWeightSum 𝒮 h𝒮) := measurable_minWeightSum 𝒮 h𝒮
  have hf2 : MemLp (minWeightSum 𝒮 h𝒮) 2 P := memLp_minWeightSum_pi μ hμ2 𝒮 h𝒮
  refine (variance_le_sum_integral_posPart_update_sub_pi μ hf hf2).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set A := {x : ι → ℝ | i ∈ argMinWeightSum 𝒮 h𝒮 x}
  have hA : MeasurableSet A := measurableSet_mem_argMinWeightSum 𝒮 h𝒮 i
  have hysq_int : Integrable (fun y : ℝ ↦ y ^ 2) (μ i) := by
    simpa using (hμ2 i).integrable_sq
  have hcoord_int : Integrable
      (fun x ↦ ∫ y, (max (minWeightSum 𝒮 h𝒮 (Function.update x i y) -
        minWeightSum 𝒮 h𝒮 x) 0) ^ 2 ∂(μ i)) P := by
    have hmp := TauCeti.measurePreserving_update_prod_pi μ i
    exact (integrable_posPart_sq
      ((hf2.comp_measurePreserving hmp).sub (hf2.comp_fst (μ i)))).integral_prod_left
  have hrhs_int : Integrable
      (fun x ↦ A.indicator (fun _ ↦ ∫ y, y ^ 2 ∂μ i) x) P :=
    (integrable_const _).indicator hA
  have hx0_ae : ∀ᵐ x ∂P, 0 ≤ x i :=
    (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hμ0 i)
  have hae_le : ∀ᵐ x ∂P,
      ∫ y, (max (minWeightSum 𝒮 h𝒮 (Function.update x i y) - minWeightSum 𝒮 h𝒮 x) 0) ^ 2 ∂(μ i) ≤
        A.indicator (fun _ ↦ ∫ y, y ^ 2 ∂μ i) x := by
    have hmp := TauCeti.measurePreserving_update_prod_pi μ i
    have hslice := (integrable_posPart_sq
      ((hf2.comp_measurePreserving hmp).sub (hf2.comp_fst (μ i)))).prod_right_ae
    filter_upwards [hx0_ae, hslice] with x hx0 hxs
    have hdom_int : Integrable
        (fun y : ℝ ↦ (A.indicator (fun _ ↦ y) x) ^ 2) (μ i) := by
      by_cases hxA : x ∈ A
      · simp only [Set.indicator_of_mem hxA]; exact hysq_int
      · simp only [Set.indicator_of_notMem hxA, zero_pow two_ne_zero]; exact integrable_zero _ _ _
    have hpt : ∀ᵐ y ∂(μ i),
        (max (minWeightSum 𝒮 h𝒮 (Function.update x i y) - minWeightSum 𝒮 h𝒮 x) 0) ^ 2 ≤
          (A.indicator (fun _ ↦ y) x) ^ 2 :=
      (hμ0 i).mono fun y hy ↦
        pow_le_pow_left₀ (le_max_right _ _)
          (posPart_minWeightSum_update_sub_le 𝒮 h𝒮 x i y hx0 hy) 2
    calc ∫ y, (max (minWeightSum 𝒮 h𝒮 (Function.update x i y) -
            minWeightSum 𝒮 h𝒮 x) 0) ^ 2 ∂(μ i)
        ≤ ∫ y, (A.indicator (fun _ ↦ y) x) ^ 2 ∂(μ i) := integral_mono_ae hxs hdom_int hpt
      _ = A.indicator (fun _ ↦ ∫ y, y ^ 2 ∂μ i) x := by
          by_cases hxA : x ∈ A
          · simp [Set.indicator_of_mem hxA]
          · simp [Set.indicator_of_notMem hxA]
  calc ∫ x, ∫ y, (max (minWeightSum 𝒮 h𝒮 (Function.update x i y) -
          minWeightSum 𝒮 h𝒮 x) 0) ^ 2 ∂(μ i) ∂P
      ≤ ∫ x, A.indicator (fun _ ↦ ∫ y, y ^ 2 ∂μ i) x ∂P :=
        integral_mono_ae hcoord_int hrhs_int hae_le
    _ = (∫ y, y ^ 2 ∂μ i) * P.real A := by
        rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]

/-- **Pivotal-edge variance bound for `minWeightSum` of independent nonnegative random weights**:
if `(w i)` is a finite family of mutually independent nonnegative square-integrable random
variables with `∫ ω, (w i ω) ^ 2 ∂P ≤ M`, then the variance of
`minWeightSum 𝒮 h𝒮 (fun i ↦ w i ω)` is at most `M` times the expected cardinality of
`argMinWeightSum 𝒮 h𝒮 (fun i ↦ w i ω)`. -/
theorem variance_minWeightSum_le_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {w : ι → Ω → ℝ}
    (hw : ∀ i, Measurable (w i)) (hindep : iIndepFun w P)
    (hw0 : ∀ i, ∀ᵐ ω ∂P, 0 ≤ w i ω) (hw2 : ∀ i, MemLp (w i) 2 P)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, ∫ ω, (w i ω) ^ 2 ∂P ≤ M)
    (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty) :
    variance (fun ω ↦ minWeightSum 𝒮 h𝒮 (fun i ↦ w i ω)) P ≤
      M * ∫ ω, ((argMinWeightSum 𝒮 h𝒮 (fun i ↦ w i ω)).card : ℝ) ∂P := by
  cases nonempty_fintype ι
  classical
  set μ : ι → Measure ℝ := fun i ↦ P.map (w i)
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hw i).aemeasurable).mpr inferInstance
  set Φ : Ω → (ι → ℝ) := fun ω i ↦ w i ω
  have hΦ : Measurable Φ := Measurable.of_eval hw
  have hmp : MeasurePreserving Φ P (Measure.pi μ) :=
    ⟨hΦ, hindep.map_fun_eq_pi_map fun i ↦ (hw i).aemeasurable⟩
  have hμ0 : ∀ i, ∀ᵐ y ∂μ i, 0 ≤ y := fun i ↦
    (ae_map_iff (hw i).aemeasurable (measurableSet_Ici (a := (0 : ℝ)))).mpr (hw0 i)
  have hμ2 : ∀ i, MemLp id 2 (μ i) := fun i ↦
    (memLp_map_measure_iff aestronglyMeasurable_id (hw i).aemeasurable).mpr (hw2 i)
  have hvar_eq : variance (fun ω ↦ minWeightSum 𝒮 h𝒮 (Φ ω)) P =
      variance (minWeightSum 𝒮 h𝒮) (Measure.pi μ) := by
    have hf := measurable_minWeightSum 𝒮 h𝒮
    have hm_eq : ∫ ω, minWeightSum 𝒮 h𝒮 (Φ ω) ∂P = ∫ x, minWeightSum 𝒮 h𝒮 x ∂Measure.pi μ := by
      rw [← hmp.map_eq, integral_map hΦ.aemeasurable
        (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)]
    have hcomp_m : AEMeasurable (fun ω ↦ minWeightSum 𝒮 h𝒮 (Φ ω)) P := (hf.comp hΦ).aemeasurable
    rw [variance_eq_integral hcomp_m, variance_eq_integral hf.aemeasurable, hm_eq]
    set m : ℝ := ∫ y, minWeightSum 𝒮 h𝒮 y ∂Measure.pi μ
    have hsq_m : Measurable (fun x : ι → ℝ ↦ (minWeightSum 𝒮 h𝒮 x - m) ^ 2) :=
      (hf.sub measurable_const).pow_const 2
    rw [← hmp.map_eq]
    exact (integral_map hΦ.aemeasurable
      (by rw [hmp.map_eq]; exact hsq_m.aestronglyMeasurable)).symm
  have hsq_eq : ∀ i, ∫ y, y ^ 2 ∂μ i = ∫ ω, (w i ω) ^ 2 ∂P := fun i ↦
    integral_map (hw i).aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable
  have hcard_int : ∀ i, Integrable
      (fun x : ι → ℝ ↦ {z : ι → ℝ | i ∈ argMinWeightSum 𝒮 h𝒮 z}.indicator (fun _ ↦ (1 : ℝ)) x)
      (Measure.pi μ) := fun i ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_mem_argMinWeightSum 𝒮 h𝒮 i)
  have hsum_ind : ∀ x : ι → ℝ,
      ∑ i : ι, {z : ι → ℝ | i ∈ argMinWeightSum 𝒮 h𝒮 z}.indicator (fun _ ↦ (1 : ℝ)) x =
        ((argMinWeightSum 𝒮 h𝒮 x).card : ℝ) := fun x ↦ by
    calc ∑ i : ι, {z : ι → ℝ | i ∈ argMinWeightSum 𝒮 h𝒮 z}.indicator (fun _ ↦ (1 : ℝ)) x
        = ∑ i : ι, if i ∈ argMinWeightSum 𝒮 h𝒮 x then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h : i ∈ argMinWeightSum 𝒮 h𝒮 x
          · simp [h]
          · simp [h]
      _ = ((argMinWeightSum 𝒮 h𝒮 x).card : ℝ) := by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_prob : ∑ i : ι, (Measure.pi μ).real {x | i ∈ argMinWeightSum 𝒮 h𝒮 x} =
      ∫ ω, ((argMinWeightSum 𝒮 h𝒮 (Φ ω)).card : ℝ) ∂P := by
    have h1 : ∑ i : ι, (Measure.pi μ).real {x | i ∈ argMinWeightSum 𝒮 h𝒮 x} =
        ∫ x, ((argMinWeightSum 𝒮 h𝒮 x).card : ℝ) ∂Measure.pi μ := by
      have hterm : ∀ i : ι, (Measure.pi μ).real {x | i ∈ argMinWeightSum 𝒮 h𝒮 x} =
          ∫ x, {z : ι → ℝ | i ∈ argMinWeightSum 𝒮 h𝒮 z}.indicator (fun _ ↦ (1 : ℝ)) x
            ∂Measure.pi μ := fun i ↦ by
        rw [integral_indicator_const _ (measurableSet_mem_argMinWeightSum 𝒮 h𝒮 i),
          smul_eq_mul, mul_one]
      simp_rw [hterm]
      rw [← integral_finsetSum _ fun i _ ↦ hcard_int i]
      exact integral_congr_ae (ae_of_all _ hsum_ind)
    rw [h1, ← hmp.map_eq, integral_map hΦ.aemeasurable
      (by rw [hmp.map_eq]; exact (measurable_card_argMinWeightSum 𝒮 h𝒮).aestronglyMeasurable)]
  calc variance (fun ω ↦ minWeightSum 𝒮 h𝒮 (fun i ↦ w i ω)) P
      = variance (minWeightSum 𝒮 h𝒮) (Measure.pi μ) := hvar_eq
    _ ≤ ∑ i : ι, (∫ y, y ^ 2 ∂μ i) * (Measure.pi μ).real {x | i ∈ argMinWeightSum 𝒮 h𝒮 x} :=
        variance_minWeightSum_pi_le μ hμ0 hμ2 𝒮 h𝒮
    _ ≤ ∑ i : ι, M * (Measure.pi μ).real {x | i ∈ argMinWeightSum 𝒮 h𝒮 x} := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hsq_eq i]
        exact mul_le_mul (hM i) le_rfl measureReal_nonneg hM0
    _ = M * ∑ i : ι, (Measure.pi μ).real {x | i ∈ argMinWeightSum 𝒮 h𝒮 x} := by
        rw [← Finset.mul_sum]
    _ = M * ∫ ω, ((argMinWeightSum 𝒮 h𝒮 (fun i ↦ w i ω)).card : ℝ) ∂P := by
        rw [hsum_prob]

/-- **Uniform cardinality variance bound for `minWeightSum`**: under the hypotheses of
`variance_minWeightSum_le_of_iIndepFun`, if every set `S ∈ 𝒮` has cardinality at most `N`, then
`variance (fun ω ↦ minWeightSum 𝒮 h𝒮 (fun i ↦ w i ω)) P ≤ M * N`. -/
theorem variance_minWeightSum_le_card {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {w : ι → Ω → ℝ}
    (hw : ∀ i, Measurable (w i)) (hindep : iIndepFun w P)
    (hw0 : ∀ i, ∀ᵐ ω ∂P, 0 ≤ w i ω) (hw2 : ∀ i, MemLp (w i) 2 P)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, ∫ ω, (w i ω) ^ 2 ∂P ≤ M)
    (𝒮 : Finset (Finset ι)) (h𝒮 : 𝒮.Nonempty) {N : ℕ} (hN : ∀ S ∈ 𝒮, S.card ≤ N) :
    variance (fun ω ↦ minWeightSum 𝒮 h𝒮 (fun i ↦ w i ω)) P ≤ M * (N : ℝ) := by
  refine (variance_minWeightSum_le_of_iIndepFun hw hindep hw0 hw2 hM0 hM 𝒮 h𝒮).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hM0
  have hmeas : Measurable (fun ω ↦ ((argMinWeightSum 𝒮 h𝒮 (fun i ↦ w i ω)).card : ℝ)) :=
    (measurable_card_argMinWeightSum 𝒮 h𝒮).comp (Measurable.of_eval hw)
  have hint : Integrable (fun ω ↦ ((argMinWeightSum 𝒮 h𝒮 (fun i ↦ w i ω)).card : ℝ)) P :=
    (integrable_const (N : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast argMinWeightSum_card_le h𝒮 hN (fun i ↦ w i ω))
  calc ∫ ω, ((argMinWeightSum 𝒮 h𝒮 (fun i ↦ w i ω)).card : ℝ) ∂P
      ≤ ∫ _ω, (N : ℝ) ∂P :=
        integral_mono hint (integrable_const (N : ℝ)) fun ω ↦ by
          exact_mod_cast argMinWeightSum_card_le h𝒮 hN (fun i ↦ w i ω)
    _ = (N : ℝ) := by simp

end PivotalVariance

/-! ### 4. Multiplicative Upper-Tail Chernoff Bound -/

section UpperTailChernoff

private lemma exp_mul_le_one_add_mul_exp_sub_one_aux {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Real.exp (t * x) ≤ 1 + x * (Real.exp t - 1) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  calc Real.exp (t * x) = Real.exp (x * t) := by rw [mul_comm]
    _ ≤ 1 - x + x * Real.exp t := hconv
    _ = 1 + x * (Real.exp t - 1) := by ring

private lemma mgf_le_exp_integral_mul_exp_sub_one_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (h01 : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf X P t ≤ Real.exp ((∫ ω, X ω ∂P) * (Real.exp t - 1)) := by
  have hXi : Integrable X P := Integrable.of_mem_Icc 0 1 hX h01
  have hpt : ∀ᵐ ω ∂P, Real.exp (t * X ω) ≤ 1 + X ω * (Real.exp t - 1) :=
    h01.mono fun _ hω ↦ exp_mul_le_one_add_mul_exp_sub_one_aux hω t
  have hint_rhs : Integrable (fun ω ↦ 1 + X ω * (Real.exp t - 1)) P :=
    (integrable_const 1).add (hXi.mul_const (Real.exp t - 1))
  have hlin : mgf X P t ≤ 1 + (∫ ω, X ω ∂P) * (Real.exp t - 1) := by
    calc mgf X P t ≤ ∫ ω, (1 + X ω * (Real.exp t - 1)) ∂P :=
          integral_mono_ae (integrable_exp_mul_of_mem_Icc hX h01) hint_rhs hpt
      _ = 1 + (∫ ω, X ω ∂P) * (Real.exp t - 1) := by
          rw [integral_add (integrable_const 1) (hXi.mul_const _), integral_mul_const]
          simp
  exact hlin.trans (by linarith [Real.add_one_le_exp ((∫ ω, X ω ∂P) * (Real.exp t - 1))])

/-- **Alon--Spencer upper-tail Chernoff bound (`≥` form)**: for mutually independent
`[0, 1]`-valued random variables `W i` (`i : ι`) with expectations bounded above by `μ₂ ≥ 0` and
any `0 < ε < 1 / 2`,
`P.real {ω | (card ι) * μ₂ * (1 + ε) ≤ ∑ i, W i ω} ≤ exp (-(ε ^ 2 / 4) * (card ι) * μ₂)`. -/
theorem measureReal_sum_ge_mul_one_add_le_exp_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {W : ι → Ω → ℝ}
    (hW : ∀ i, Measurable (W i)) (hindep : iIndepFun W P)
    (hW01 : ∀ i, ∀ᵐ ω ∂P, W i ω ∈ Set.Icc (0 : ℝ) 1)
    {μ₂ ε : ℝ} (hμ₂ : 0 ≤ μ₂) (hmean : ∀ i, ∫ ω, W i ω ∂P ≤ μ₂)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    P.real {ω | (Fintype.card ι : ℝ) * μ₂ * (1 + ε) ≤ ∑ i : ι, W i ω} ≤
      Real.exp (-(ε ^ 2 / 4) * (Fintype.card ι : ℝ) * μ₂) := by
  set M : ℝ := (Fintype.card ι : ℝ) * μ₂
  have hM0 : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) hμ₂
  have hWaem : ∀ i ∈ (Finset.univ : Finset ι), AEMeasurable (W i) P :=
    fun i _ ↦ (hW i).aemeasurable
  have hint_sum : Integrable (fun ω ↦ Real.exp (ε * ∑ i : ι, W i ω)) P :=
    hindep.integrable_exp_mul_sum_of_aemeasurable hWaem fun i _ ↦
      integrable_exp_mul_of_mem_Icc (hW i).aemeasurable (hW01 i)
  have hmgf_sum : mgf (fun ω ↦ ∑ i : ι, W i ω) P ε ≤
      Real.exp ((∑ i : ι, ∫ ω, W i ω ∂P) * (Real.exp ε - 1)) := by
    rw [hindep.mgf_sum_of_aemeasurable hWaem, Finset.sum_mul, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i _ ↦
      mgf_le_exp_integral_mul_exp_sub_one_aux (hW i).aemeasurable (hW01 i) ε
  have hsum_le : ∑ i : ι, ∫ ω, W i ω ∂P ≤ M := by
    calc ∑ i : ι, ∫ ω, W i ω ∂P ≤ ∑ _i : ι, μ₂ := Finset.sum_le_sum fun i _ ↦ hmean i
      _ = M := by simp [M]
  have hexp_sub : 0 ≤ Real.exp ε - 1 := by linarith [Real.add_one_le_exp ε]
  have hexp_le : Real.exp ε - 1 ≤ ε + 3 / 4 * ε ^ 2 := by
    have hq := Real.exp_le_one_add_add_sq_div_of_le (le_refl ε) hε0.le (by linarith)
    have hden : 0 < 2 * (1 - ε / 3) := by linarith
    have hdiv : ε ^ 2 / (2 * (1 - ε / 3)) ≤ 3 / 4 * ε ^ 2 := by
      rw [div_le_iff₀ hden]
      nlinarith
    linarith
  calc P.real {ω | M * (1 + ε) ≤ ∑ i : ι, W i ω}
      ≤ Real.exp (-ε * (M * (1 + ε))) * mgf (fun ω ↦ ∑ i : ι, W i ω) P ε :=
        measure_ge_le_exp_mul_mgf (M * (1 + ε)) hε0.le hint_sum
    _ ≤ Real.exp (-ε * (M * (1 + ε))) *
          Real.exp ((∑ i : ι, ∫ ω, W i ω ∂P) * (Real.exp ε - 1)) := by
        gcongr
    _ ≤ Real.exp (-ε * (M * (1 + ε))) * Real.exp (M * (Real.exp ε - 1)) := by
        gcongr
    _ = Real.exp (-ε * (M * (1 + ε)) + M * (Real.exp ε - 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(ε ^ 2 / 4) * (Fintype.card ι : ℝ) * μ₂) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left hexp_le hM0
        have halg : -(ε ^ 2 / 4) * (Fintype.card ι : ℝ) * μ₂ = -ε * (M * (1 + ε)) +
            M * (ε + 3 / 4 * ε ^ 2) := by
          dsimp only [M]; ring
        linarith

/-- **Alon--Spencer upper-tail Chernoff bound (`>` form)**: for mutually independent
`[0, 1]`-valued random variables `W i` (`i : ι`) with expectations bounded above by `μ₂ ≥ 0` and
any `0 < ε < 1 / 2`,
`P.real {ω | (card ι) * μ₂ * (1 + ε) < ∑ i, W i ω} ≤ exp (-(ε ^ 2 / 4) * (card ι) * μ₂)`. -/
theorem measureReal_sum_gt_mul_one_add_le_exp_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {W : ι → Ω → ℝ}
    (hW : ∀ i, Measurable (W i)) (hindep : iIndepFun W P)
    (hW01 : ∀ i, ∀ᵐ ω ∂P, W i ω ∈ Set.Icc (0 : ℝ) 1)
    {μ₂ ε : ℝ} (hμ₂ : 0 ≤ μ₂) (hmean : ∀ i, ∫ ω, W i ω ∂P ≤ μ₂)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    P.real {ω | (Fintype.card ι : ℝ) * μ₂ * (1 + ε) < ∑ i : ι, W i ω} ≤
      Real.exp (-(ε ^ 2 / 4) * (Fintype.card ι : ℝ) * μ₂) := by
  refine (measureReal_mono (fun ω hω ↦ ?_)).trans
    (measureReal_sum_ge_mul_one_add_le_exp_of_iIndepFun hW hindep hW01 hμ₂ hmean hε0 hε1)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact le_of_lt hω

end UpperTailChernoff

/-! ### 5. Variance of a Sum -/

section VarianceAdd

/-- **Variance of a sum**: for any two square-integrable real-valued random variables `X` and `Y`
on a probability space `(Ω, P)`, `variance (X + Y) P ≤ 2 * (variance X P + variance Y P)`. -/
theorem variance_add_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    variance (fun ω ↦ X ω + Y ω) P ≤ 2 * (variance X P + variance Y P) := by
  have hX1 : Integrable X P := hX.integrable one_le_two
  have hY1 : Integrable Y P := hY.integrable one_le_two
  have hXc : MemLp (fun ω ↦ X ω - ∫ ω', X ω' ∂P) 2 P := hX.sub (memLp_const _)
  have hYc : MemLp (fun ω ↦ Y ω - ∫ ω', Y ω' ∂P) 2 P := hY.sub (memLp_const _)
  have hXc2 : Integrable (fun ω ↦ (X ω - ∫ ω', X ω' ∂P) ^ 2) P := by
    simpa using hXc.integrable_sq
  have hYc2 : Integrable (fun ω ↦ (Y ω - ∫ ω', Y ω' ∂P) ^ 2) P := by
    simpa using hYc.integrable_sq
  have hXYc : MemLp (fun ω ↦ (X ω + Y ω) - ∫ ω', (X ω' + Y ω') ∂P) 2 P :=
    (hX.add hY).sub (memLp_const _)
  have hXYc2 : Integrable (fun ω ↦ ((X ω + Y ω) - ∫ ω', (X ω' + Y ω') ∂P) ^ 2) P := by
    simpa using hXYc.integrable_sq
  have hXYm : AEMeasurable (fun ω ↦ X ω + Y ω) P := (hX.add hY).aemeasurable
  rw [variance_eq_integral hXYm, variance_eq_integral hX.aemeasurable,
    variance_eq_integral hY.aemeasurable]
  calc ∫ ω, ((X ω + Y ω) - ∫ ω', (X ω' + Y ω') ∂P) ^ 2 ∂P
      ≤ ∫ ω, (2 * ((X ω - ∫ ω', X ω' ∂P) ^ 2 + (Y ω - ∫ ω', Y ω' ∂P) ^ 2)) ∂P := by
        refine integral_mono hXYc2 ((hXc2.add hYc2).const_mul 2) fun ω ↦ ?_
        rw [integral_add hX1 hY1]
        have hsq : 0 ≤ ((X ω - ∫ ω', X ω' ∂P) - (Y ω - ∫ ω', Y ω' ∂P)) ^ 2 := sq_nonneg _
        nlinarith
    _ = 2 * (∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 2 ∂P + ∫ ω, (Y ω - ∫ ω', Y ω' ∂P) ^ 2 ∂P) := by
        rw [integral_const_mul, integral_add hXc2 hYc2]

end VarianceAdd

end Papers.arxiv_2301_04800
