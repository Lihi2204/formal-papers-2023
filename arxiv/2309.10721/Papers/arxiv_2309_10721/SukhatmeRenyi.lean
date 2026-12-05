module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Galganov, Andrii Ilienko, "Short
   cycles of random permutations with cycle weights: point processes approach",
   arXiv:2309.10721, https://arxiv.org/abs/2309.10721, DOI:
   https://doi.org/10.1016/j.spl.2024.110169. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import TauCeti.Probability.Distributions.Dirichlet.Spacing
public import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Sukhatme–Rényi Exponential Spacing Decomposition and Uniform Spacing Extrema

Sukhatme–Rényi exponential order-spacing decomposition and its application to the joint and
marginal distributions of the minimum and maximum spacings of an i.i.d. uniform sample on
$[0, 1]$, as used in the proof of Proposition `\ref{prop:fixed_points_stats}` and Eq.
`\eqref{eq:Uspac}` of Galganov–Ilienko (2024).

## Main declarations

- `rawExpSpacingsLinearEquiv`: linear equivalence sending `y : Fin n → ℝ`
  to `((n - i.1 : ℕ) : ℝ) * (y i - y (i - 1))` (with `y (-1) = 0`).
- `expOrderSpacings`, `expOrderSpacings_def`,
  `expOrderSpacings_apply`, `measurable_expOrderSpacings`:
  normalized exponential order-statistic spacings.
- `map_expOrderSpacings_pi_expMeasure`,
  `hasLaw_expOrderSpacings_iid_expMeasure`: Sukhatme–Rényi decomposition.
- `minUniformSpacing`, `maxUniformSpacing`,
  `map_uniformSpacings_extrema_eq_expExtremaRatio`: uniform spacing
  extrema and Eq. `\eqref{eq:Uspac}`.
- `expMinSpacingRatio`, `expMaxSpacingRatio`,
  `map_uniformSpacings_extrema_eq_expRatio`,
  `map_minUniformSpacing_eq`, `map_maxUniformSpacing_eq`:
  joint and marginal exponential-ratio distributional formulas and random-variable laws.

## Source correspondence

Source file: `Cycles.tex` (`arXiv:2309.10721`):

- Sukhatme–Rényi decomposition (proof of Proposition `\ref{prop:fixed_points_stats}`):
  `expOrderSpacings`, `map_expOrderSpacings_pi_expMeasure`,
  `hasLaw_expOrderSpacings_iid_expMeasure`.
- Eq. `\eqref{eq:Uspac}`: `minUniformSpacing`,
  `maxUniformSpacing`,
  `map_uniformSpacings_extrema_eq_expExtremaRatio`.
- Ratio formulas in Proposition `\ref{prop:fixed_points_stats}`:
  `expMinSpacingRatio`, `expMaxSpacingRatio`,
  `map_uniformSpacings_extrema_eq_expRatio`,
  `map_minUniformSpacing_eq`, `map_maxUniformSpacing_eq`,
  `hasLaw_expSpacingRatio_iid_expMeasure`.

-/

@[expose] public section

noncomputable section

open Finset Function MeasureTheory ProbabilityTheory Set
open TauCeti.Probability (dirichletMeasure dirichletNormalize uniformMeasure)
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2309_10721

section SukhatmeRenyi

/-- Linear equivalence mapping `y : Fin n → ℝ` to the scaled successive differences
`((n - i.1 : ℕ) : ℝ) * (y i - y (i - 1))`, with `y (-1) = 0`. -/
def rawExpSpacingsLinearEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  (TauCeti.partialSumsLinearEquiv ℝ n).symm.trans
    { toFun := fun z i ↦ ((n - i.1 : ℕ) : ℝ) * z i
      invFun := fun x i ↦ x i / ((n - i.1 : ℕ) : ℝ)
      left_inv := fun z ↦ by
        ext i
        exact mul_div_cancel_left₀ (z i) (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt i.isLt))
      right_inv := fun x ↦ by
        ext i
        exact mul_div_cancel₀ (x i) (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt i.isLt))
      map_add' := fun x y ↦ by ext i; dsimp only [Pi.add_apply]; ring
      map_smul' := fun c x ↦ by
        ext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

@[simp]
theorem rawExpSpacingsLinearEquiv_apply (n : ℕ) (y : Fin n → ℝ) (i : Fin n) :
    rawExpSpacingsLinearEquiv n y i = ((n - i.1 : ℕ) : ℝ) * (y i -
      if 0 < i.1 then y ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0) := by
  rw [rawExpSpacingsLinearEquiv, LinearEquiv.trans_apply]
  change ((n - i.1 : ℕ) : ℝ) * ((TauCeti.partialSumsLinearEquiv ℝ n).symm y i) = _
  rw [TauCeti.partialSumsLinearEquiv_symm_apply]; congr 1; rw [Fin.cons_succ]; congr 1
  split_ifs with hi
  · let j : Fin n := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    rw [show i.castSucc = j.succ by ext; simp [j]; omega, Fin.cons_succ]
  · rw [show i.castSucc = 0 by ext; simp; omega, Fin.cons_zero]

@[simp]
theorem rawExpSpacingsLinearEquiv_symm_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    (rawExpSpacingsLinearEquiv n).symm x i =
      TauCeti.partialSumsLinearEquiv ℝ n (fun j ↦ x j / ((n - j.1 : ℕ) : ℝ)) i := by
  rw [rawExpSpacingsLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm]; rfl

private lemma partialSum_succ_eq_sum_Iic {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    Fin.partialSum x i.succ = ∑ j ∈ Finset.Iic i, x j := by
  rw [Fin.partialSum, List.sum_take_ofFn]; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

private lemma prod_fin_sub_eq_factorial (n : ℕ) : ∏ i : Fin n, (n - i.1) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Nat.factorial_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]

/-- The inverse spacing transformation preserves the total coordinate sum. -/
theorem sum_rawExpSpacingsLinearEquiv_symm (n : ℕ) (x : Fin n → ℝ) :
    ∑ k : Fin n, (rawExpSpacingsLinearEquiv n).symm x k = ∑ i : Fin n, x i := by
  have hterm (k : Fin n) : (rawExpSpacingsLinearEquiv n).symm x k =
      ∑ i : Fin n, if i ≤ k then x i / ((n - i.1 : ℕ) : ℝ) else 0 := by
    rw [rawExpSpacingsLinearEquiv_symm_apply, TauCeti.partialSumsLinearEquiv_apply,
      partialSum_succ_eq_sum_Iic, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum : (∑ k : Fin n, if i ≤ k then x i / ((n - i.1 : ℕ) : ℝ) else 0) =
      (#(Finset.Ici i) : ℝ) * (x i / ((n - i.1 : ℕ) : ℝ)) := by
    rw [← Finset.sum_filter, show Finset.univ.filter (fun k : Fin n ↦ i ≤ k) = Finset.Ici i by
      ext k; simp, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, Fin.card_Ici, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt i.isLt))]

/-- Pushing forward product Lebesgue measure along `(rawExpSpacingsLinearEquiv n).symm`
multiplies volume by `n!`. -/
theorem volume_map_rawExpSpacingsLinearEquiv_symm (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).map (rawExpSpacingsLinearEquiv n).symm =
      (n.factorial : ℝ≥0∞) • volume := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i : Fin n ↦ ((n - i.1 : ℕ) : ℝ)⁻¹
  let scaleMap : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' D
  have hcomp : ((rawExpSpacingsLinearEquiv n).symm : (Fin n → ℝ) → Fin n → ℝ) =
      (TauCeti.partialSumsLinearEquiv ℝ n) ∘ scaleMap := by
    funext x; ext i; rw [rawExpSpacingsLinearEquiv_symm_apply]
    simp only [Function.comp_apply, TauCeti.partialSumsLinearEquiv_apply]
    congr 1; funext j; rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]; simp [div_eq_inv_mul]
  have hmeas_ps : Measurable (TauCeti.partialSumsLinearEquiv ℝ n : (Fin n → ℝ) → Fin n → ℝ) :=
    (TauCeti.measurePreserving_partialSumsLinearEquiv n).measurable
  have hdet_eq : LinearMap.det scaleMap = (n.factorial : ℝ)⁻¹ := by
    rw [show scaleMap = Matrix.toLin' D from rfl, LinearMap.det_toLin', Matrix.det_diagonal]
    simp only [Finset.prod_inv_distrib]; congr 1; exact_mod_cast prod_fin_sub_eq_factorial n
  have hsc_map : (volume : Measure (Fin n → ℝ)).map scaleMap = (n.factorial : ℝ≥0∞) • volume := by
    have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := scaleMap)
      (by rw [hdet_eq]; exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
    rwa [hdet_eq, inv_inv, abs_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at h
  rw [hcomp, ← Measure.map_map hmeas_ps scaleMap.continuous_of_finiteDimensional.measurable,
    hsc_map, Measure.map_smul _ hmeas_ps.aemeasurable,
    (TauCeti.measurePreserving_partialSumsLinearEquiv n).map_eq]

private lemma rawExpSpacingsLinearEquiv_symm_mem_iff (n : ℕ) (x : Fin n → ℝ) :
    (StrictMono ((rawExpSpacingsLinearEquiv n).symm x) ∧
      ∀ i, 0 < (rawExpSpacingsLinearEquiv n).symm x i) ↔ ∀ i, 0 < x i := by
  let y := (rawExpSpacingsLinearEquiv n).symm x
  have hy_sum (k : Fin n) :
      y k = ∑ i ∈ Finset.Iic k, x i / ((n - i.1 : ℕ) : ℝ) := by
    rw [show y = (rawExpSpacingsLinearEquiv n).symm x from rfl,
      rawExpSpacingsLinearEquiv_symm_apply, TauCeti.partialSumsLinearEquiv_apply,
      partialSum_succ_eq_sum_Iic]
  constructor
  · rintro ⟨hmono, hpos⟩ i
    rw [show x i = rawExpSpacingsLinearEquiv n y i from
      (rawExpSpacingsLinearEquiv n).apply_symm_apply x ▸ rfl, rawExpSpacingsLinearEquiv_apply]
    refine mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.isLt)) ?_
    split_ifs with hi
    · exact sub_pos.mpr (hmono (show (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ :
        Fin n) < i by change _ < i.1; simp only; omega))
    · simpa [y] using hpos i
  · intro hx
    have hu (i : Fin n) : 0 < x i / ((n - i.1 : ℕ) : ℝ) :=
      div_pos (hx i) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.isLt))
    refine ⟨fun i j hij ↦ ?_, fun k ↦ ?_⟩
    · rw [show (rawExpSpacingsLinearEquiv n).symm x i = y i from rfl,
        show (rawExpSpacingsLinearEquiv n).symm x j = y j from rfl, hy_sum i, hy_sum j,
        show Finset.Iic j = Finset.Iic i ∪ (Finset.Iic j \ Finset.Iic i) from
          (Finset.union_sdiff_of_subset (Finset.Iic_subset_Iic.mpr hij.le)).symm,
        Finset.sum_union disjoint_sdiff_self_right]
      exact lt_add_of_pos_right _ (Finset.sum_pos (fun k _ ↦ hu k)
        ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr le_rfl, by simp [not_le.mpr hij]⟩⟩)
    · rw [show (rawExpSpacingsLinearEquiv n).symm x k = y k from rfl, hy_sum k]
      exact Finset.sum_pos (fun i _ ↦ hu i) ⟨k, Finset.mem_Iic.mpr le_rfl⟩

/-- Normalized order-statistic spacings of a tuple `y : Fin n → ℝ`:
`((n - i.1 : ℕ) : ℝ) * (y_{(i)} - y_{(i-1)})` with `y_{(-1)} = 0`. -/
def expOrderSpacings (n : ℕ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((n - i.1 : ℕ) : ℝ) * (TauCeti.orderStatistic i y -
    if 0 < i.1 then TauCeti.orderStatistic ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ y
    else 0)

/-- Definitional equality for `expOrderSpacings`. -/
theorem expOrderSpacings_def (n : ℕ) (y : Fin n → ℝ) : expOrderSpacings n y = fun i ↦
    ((n - i.1 : ℕ) : ℝ) * (TauCeti.orderStatistic i y - if 0 < i.1 then
      TauCeti.orderStatistic ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ y else 0) :=
  rfl

@[simp, grind =]
theorem expOrderSpacings_apply (n : ℕ) (y : Fin n → ℝ) (i : Fin n) :
    expOrderSpacings n y i = ((n - i.1 : ℕ) : ℝ) * (TauCeti.orderStatistic i y - if 0 < i.1 then
      TauCeti.orderStatistic ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ y else 0) :=
  rfl

/-- `expOrderSpacings` applies `rawExpSpacingsLinearEquiv` to the sorted order statistics. -/
theorem expOrderSpacings_eq_rawExpSpacingsLinearEquiv (n : ℕ) (y : Fin n → ℝ) :
    expOrderSpacings n y = rawExpSpacingsLinearEquiv n (fun i ↦ TauCeti.orderStatistic i y) := by
  ext i; rw [expOrderSpacings_apply, rawExpSpacingsLinearEquiv_apply]

/-- Normalized exponential order-statistic spacings are measurable. -/
@[fun_prop]
theorem measurable_expOrderSpacings (n : ℕ) : Measurable (expOrderSpacings n) := by
  rw [show expOrderSpacings n =
      (rawExpSpacingsLinearEquiv n) ∘ fun y i ↦ TauCeti.orderStatistic i y from
    funext (expOrderSpacings_eq_rawExpSpacingsLinearEquiv n)]
  exact (rawExpSpacingsLinearEquiv n).toContinuousLinearEquiv.continuous.measurable.comp
    (by fun_prop)

private lemma measurableSet_forall_pos (n : ℕ) : MeasurableSet {x : Fin n → ℝ | ∀ i, 0 < x i} := by
  rw [show {x : Fin n → ℝ | ∀ i, 0 < x i} = ⋂ i : Fin n, {x : Fin n → ℝ | 0 < x i} by ext; simp]
  exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)

private lemma pi_expMeasure_one_eq_withDensity (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1) =
      (volume : Measure (Fin n → ℝ)).withDensity ({x : Fin n → ℝ | ∀ i, 0 < x i}.indicator
        fun x ↦ ENNReal.ofReal (Real.exp (-∑ i, x i))) := by
  have hae : ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ expMeasure 1,
      x ∈ {x : Fin n → ℝ | ∀ i, 0 < x i} :=
    TauCeti.Probability.ae_pos_pi_gammaMeasure (fun _ : Fin n ↦ 1) (fun _ ↦ 1)
  have hρ_eq : (Measure.pi fun _ : Fin n ↦ expMeasure 1) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun x ↦ ∏ i : Fin n, gammaPDF 1 1 (x i)) :=
    TauCeti.Probability.pi_gammaMeasure_eq_withDensity (fun _ ↦ 1) (fun _ ↦ 1)
  rw [(Measure.restrict_eq_self_of_ae_mem hae).symm, hρ_eq,
    restrict_withDensity (measurableSet_forall_pos n),
    ← withDensity_indicator (measurableSet_forall_pos n)]
  congr 1; ext x; by_cases hx : x ∈ {x : Fin n → ℝ | ∀ i, 0 < x i}
  · simp only [Set.indicator_of_mem hx]
    have hxi (i : Fin n) : gammaPDF 1 1 (x i) = ENNReal.ofReal (Real.exp (-x i)) := by
      change exponentialPDF 1 (x i) = _; rw [exponentialPDF_of_nonneg (hx i).le]; simp
    simp_rw [hxi]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le,
      ← Real.exp_sum, Finset.sum_neg_distrib]
  · simp only [Set.indicator_of_notMem hx]

/-- **Sukhatme–Rényi decomposition (product-measure form).** The normalized order-statistic
spacings `expOrderSpacings n` preserve the `n`-fold product of unit-rate exponential
distributions. -/
theorem map_expOrderSpacings_pi_expMeasure (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).map (expOrderSpacings n) =
      Measure.pi fun _ : Fin n ↦ expMeasure 1 := by
  let ρ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let F := rawExpSpacingsLinearEquiv n
  let posSet : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i}
  let monoSet : Set (Fin n → ℝ) := {y | StrictMono y ∧ ∀ i, 0 < y i}
  let expDens : (Fin n → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-∑ i, x i))
  have hF_meas : Measurable (F : (Fin n → ℝ) → Fin n → ℝ) :=
    F.toContinuousLinearEquiv.continuous.measurable
  have hFs_meas : Measurable (F.symm : (Fin n → ℝ) → Fin n → ℝ) :=
    F.symm.toContinuousLinearEquiv.continuous.measurable
  have hdens_comp : posSet.indicator expDens = (monoSet.indicator expDens) ∘ F.symm := by
    ext x; simp only [Function.comp_apply, expDens]
    by_cases hx : x ∈ posSet
    · rw [Set.indicator_of_mem hx,
        Set.indicator_of_mem ((rawExpSpacingsLinearEquiv_symm_mem_iff n x).mpr hx),
        sum_rawExpSpacingsLinearEquiv_symm]
    · have hy : F.symm x ∉ monoSet := fun h ↦ hx ((rawExpSpacingsLinearEquiv_symm_mem_iff n x).mp h)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
  have hrhs_restrict : (volume : Measure (Fin n → ℝ)).withDensity (monoSet.indicator expDens) =
      ρ.restrict {y | StrictMono y} := by
    have hind : monoSet.indicator expDens =
        {y : Fin n → ℝ | StrictMono y}.indicator (posSet.indicator expDens) := by
      ext y; by_cases h1 : StrictMono y <;> by_cases h2 : ∀ i, 0 < y i <;>
        simp [monoSet, posSet, h1, h2]
    dsimp only [ρ]
    rw [pi_expMeasure_one_eq_withDensity,
      restrict_withDensity TauCeti.measurableSet_setOf_strictMono, hind,
      withDensity_indicator TauCeti.measurableSet_setOf_strictMono]
  have hρ_symm : ρ.map F.symm = n.factorial • ρ.restrict {y | StrictMono y} := by
    have hψ_meas : Measurable (monoSet.indicator expDens) :=
      (by fun_prop : Measurable expDens).indicator
        (TauCeti.measurableSet_setOf_strictMono.inter (measurableSet_forall_pos n))
    dsimp only [ρ]
    conv_lhs => rw [pi_expMeasure_one_eq_withDensity, hdens_comp]
    rw [Measure.map_withDensity_comp hFs_meas hψ_meas, volume_map_rawExpSpacingsLinearEquiv_symm,
      withDensity_smul_measure, hrhs_restrict, Nat.cast_smul_eq_nsmul]
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hord : ρ.map (fun y i ↦ TauCeti.orderStatistic i y) =
      n.factorial • ρ.restrict {y | StrictMono y} := TauCeti.Probability.map_orderStatistics_pi
  calc
    ρ.map (expOrderSpacings n) = (ρ.map (fun y i ↦ TauCeti.orderStatistic i y)).map F := by
      rw [Measure.map_map hF_meas (by fun_prop)]
      congr 1; funext y; exact expOrderSpacings_eq_rawExpSpacingsLinearEquiv n y
    _ = (ρ.map F.symm).map F := by rw [hord, hρ_symm]
    _ = ρ := by
      rw [Measure.map_map hF_meas hFs_meas,
        show (F ∘ F.symm : (Fin n → ℝ) → Fin n → ℝ) = id by ext x i; simp, Measure.map_id]

/-- **Sukhatme–Rényi decomposition (random-variable joint law).** The normalized order-statistic
spacings of `n` independent unit-rate exponential random variables have the `n`-fold product
unit-rate exponential law. -/
theorem hasLaw_expOrderSpacings_iid_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {Y : Fin n → Ω → ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) (expMeasure 1) P) :
    HasLaw (fun ω ↦ expOrderSpacings n (fun j ↦ Y j ω))
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) P :=
  HasLaw.fun_comp ⟨(measurable_expOrderSpacings n).aemeasurable,
    map_expOrderSpacings_pi_expMeasure n⟩ (hindep.hasLaw_pi hlaw)

/-- Each normalized order-statistic spacing of `n` i.i.d. unit-rate exponential random variables
has the unit-rate exponential law. -/
theorem hasLaw_expOrderSpacings_eval_iid_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {Y : Fin n → Ω → ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) (expMeasure 1) P) (i : Fin n) :
    HasLaw (fun ω ↦ expOrderSpacings n (fun j ↦ Y j ω) i) (expMeasure 1) P := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  exact (measurePreserving_eval (fun _ : Fin n ↦ expMeasure (1 : ℝ)) i).fun_comp_hasLaw
    (hasLaw_expOrderSpacings_iid_expMeasure hindep hlaw)

/-- The normalized order-statistic spacings of `n` i.i.d. unit-rate exponential random variables
are mutually independent. -/
theorem iIndepFun_expOrderSpacings_iid_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {Y : Fin n → Ω → ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) (expMeasure 1) P) :
    iIndepFun (fun i ω ↦ expOrderSpacings n (fun j ↦ Y j ω) i) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact (iIndepFun_iff_hasLaw_pi_pi
    (hasLaw_expOrderSpacings_eval_iid_expMeasure hindep hlaw)).mpr
    (hasLaw_expOrderSpacings_iid_expMeasure hindep hlaw)

end SukhatmeRenyi

section UniformSpacingsExtrema

private lemma measurable_univ_inf' {α : Type*} [MeasurableSpace α] {k : ℕ}
    (f : Fin (k + 1) → α → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i x) := by
  rw [show (fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i x)) =
      Finset.univ.inf' Finset.univ_nonempty f by ext x; simp]
  exact Finset.inf'_induction Finset.univ_nonempty f (p := Measurable)
    (fun _ ha _ hb ↦ ha.inf hb) fun i _ ↦ hf i

private lemma measurable_univ_sup' {α : Type*} [MeasurableSpace α] {k : ℕ}
    (f : Fin (k + 1) → α → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x) := by
  rw [show (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x)) =
      Finset.univ.sup' Finset.univ_nonempty f by ext x; simp]
  exact Finset.sup'_induction Finset.univ_nonempty f (p := Measurable)
    (fun _ ha _ hb ↦ ha.sup hb) fun i _ ↦ hf i

/-- Minimum spacing among `r` sorted points in `[0, 1]` with endpoints `0` and `1` adjoined. -/
def minUniformSpacing (r : ℕ) (u : Fin r → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i u))

/-- Definitional equality for `minUniformSpacing`. -/
theorem minUniformSpacing_def (r : ℕ) (u : Fin r → ℝ) : minUniformSpacing r u =
    Finset.univ.inf' Finset.univ_nonempty
      (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i u)) := rfl

@[simp, grind =]
theorem minUniformSpacing_zero (u : Fin 0 → ℝ) : minUniformSpacing 0 u = 1 := by
  rw [minUniformSpacing_def, TauCeti.tupleSpacings_empty]; simp

/-- Maximum spacing among `r` sorted points in `[0, 1]` with endpoints `0` and `1` adjoined. -/
def maxUniformSpacing (r : ℕ) (u : Fin r → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i u))

/-- Definitional equality for `maxUniformSpacing`. -/
theorem maxUniformSpacing_def (r : ℕ) (u : Fin r → ℝ) : maxUniformSpacing r u =
    Finset.univ.sup' Finset.univ_nonempty
      (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i u)) := rfl

@[simp, grind =]
theorem maxUniformSpacing_zero (u : Fin 0 → ℝ) : maxUniformSpacing 0 u = 1 := by
  rw [maxUniformSpacing_def, TauCeti.tupleSpacings_empty]; simp

/-- Measurability of `minUniformSpacing r`. -/
@[fun_prop]
theorem measurable_minUniformSpacing (r : ℕ) : Measurable (minUniformSpacing r) :=
  measurable_univ_inf' (fun i u ↦ TauCeti.tupleSpacings 0 1 (fun k ↦ TauCeti.orderStatistic k u) i)
    fun i ↦ (measurable_pi_apply i).comp ((TauCeti.measurable_tupleSpacings 0 1).comp (by fun_prop))

/-- Measurability of `maxUniformSpacing r`. -/
@[fun_prop]
theorem measurable_maxUniformSpacing (r : ℕ) : Measurable (maxUniformSpacing r) :=
  measurable_univ_sup' (fun i u ↦ TauCeti.tupleSpacings 0 1 (fun k ↦ TauCeti.orderStatistic k u) i)
    fun i ↦ (measurable_pi_apply i).comp ((TauCeti.measurable_tupleSpacings 0 1).comp (by fun_prop))

/-- Exponential-ratio formula for the minimum uniform spacing. -/
def expMinSpacingRatio (r : ℕ) (x : Fin (r + 1) → ℝ) : ℝ :=
  x (Fin.last r) / (((r + 1 : ℕ) : ℝ) * ∑ i : Fin (r + 1), x i)

/-- Definitional equality for `expMinSpacingRatio`. -/
theorem expMinSpacingRatio_def (r : ℕ) (x : Fin (r + 1) → ℝ) : expMinSpacingRatio r x =
    x (Fin.last r) / (((r + 1 : ℕ) : ℝ) * ∑ i : Fin (r + 1), x i) := rfl

/-- At `r = 0`, `expMinSpacingRatio 0 x = 1` whenever `x 0 ≠ 0`. -/
theorem expMinSpacingRatio_zero {x : Fin 1 → ℝ} (hx : x 0 ≠ 0) : expMinSpacingRatio 0 x = 1 := by
  rw [expMinSpacingRatio_def]; simp [div_self hx]

/-- Measurability of `expMinSpacingRatio r`. -/
@[fun_prop]
theorem measurable_expMinSpacingRatio (r : ℕ) : Measurable (expMinSpacingRatio r) :=
  (measurable_pi_apply (Fin.last r)).div
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i))

/-- Exponential-ratio formula for the maximum uniform spacing. -/
def expMaxSpacingRatio (r : ℕ) (x : Fin (r + 1) → ℝ) : ℝ :=
  (∑ i : Fin (r + 1), x i / ((i.1 + 1 : ℕ) : ℝ)) / ∑ i : Fin (r + 1), x i

/-- Definitional equality for `expMaxSpacingRatio`. -/
theorem expMaxSpacingRatio_def (r : ℕ) (x : Fin (r + 1) → ℝ) : expMaxSpacingRatio r x =
    (∑ i : Fin (r + 1), x i / ((i.1 + 1 : ℕ) : ℝ)) / ∑ i : Fin (r + 1), x i := rfl

/-- At `r = 0`, `expMaxSpacingRatio 0 x = 1` whenever `x 0 ≠ 0`. -/
theorem expMaxSpacingRatio_zero {x : Fin 1 → ℝ} (hx : x 0 ≠ 0) : expMaxSpacingRatio 0 x = 1 := by
  rw [expMaxSpacingRatio_def]; simp [div_self hx]

/-- Measurability of `expMaxSpacingRatio r`. -/
@[fun_prop]
theorem measurable_expMaxSpacingRatio (r : ℕ) : Measurable (expMaxSpacingRatio r) :=
  (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).div_const _).div
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)

private lemma inf'_div_const {ι : Type*} [Fintype ι] [Nonempty ι] (y : ι → ℝ) {c : ℝ}
    (hc : 0 < c) : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ y i / c) =
      (Finset.univ.inf' Finset.univ_nonempty y) / c :=
  eq_of_forall_le_iff fun _ ↦ by
    simp only [Finset.le_inf'_iff, Finset.mem_univ, forall_true_left, le_div_iff₀ hc]

private lemma sup'_div_const {ι : Type*} [Fintype ι] [Nonempty ι] (y : ι → ℝ) {c : ℝ}
    (hc : 0 < c) : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i / c) =
      (Finset.univ.sup' Finset.univ_nonempty y) / c :=
  eq_of_forall_ge_iff fun _ ↦ by
    simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_true_left, div_le_iff₀ hc]

/-- Joint law of the minimum and maximum uniform spacings expressed as ratios of the
minimum and maximum of `r + 1` i.i.d. unit-rate exponential random variables to their sum. -/
theorem map_uniformSpacings_extrema_eq_expExtremaRatio (r : ℕ) :
    (Measure.pi fun _ : Fin r ↦ uniformMeasure 0 1).map
        (fun u ↦ (minUniformSpacing r u, maxUniformSpacing r u)) =
      (Measure.pi fun _ : Fin (r + 1) ↦ expMeasure 1).map
        (fun y ↦ ((Finset.univ.inf' Finset.univ_nonempty y) / ∑ i : Fin (r + 1), y i,
          (Finset.univ.sup' Finset.univ_nonempty y) / ∑ i : Fin (r + 1), y i)) := by
  let extPair : EuclideanSpace ℝ (Fin (r + 1)) → ℝ × ℝ := fun v ↦
    (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v i),
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i))
  have hext_meas : Measurable extPair :=
    (measurable_univ_inf' (fun i (v : EuclideanSpace ℝ (Fin (r + 1))) ↦ v i) fun i ↦
      (PiLp.continuous_apply 2 _ i).measurable).prodMk
    (measurable_univ_sup' (fun i (v : EuclideanSpace ℝ (Fin (r + 1))) ↦ v i) fun i ↦
      (PiLp.continuous_apply 2 _ i).measurable)
  have hsp_meas : Measurable (fun u : Fin r → ℝ ↦
      (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm
        (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i u))) :=
    (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm.continuous.measurable.comp
      ((TauCeti.measurable_tupleSpacings 0 1).comp (by fun_prop))
  have hae_sum : ∀ᵐ y ∂(Measure.pi fun _ : Fin (r + 1) ↦ expMeasure 1),
      0 < ∑ i : Fin (r + 1), y i :=
    TauCeti.Probability.ae_pos_sum_pi_gammaMeasure (fun _ ↦ 1) (fun _ ↦ 1)
  calc
    (Measure.pi fun _ : Fin r ↦ uniformMeasure 0 1).map
        (fun u ↦ (minUniformSpacing r u, maxUniformSpacing r u))
      = ((Measure.pi fun _ : Fin r ↦ uniformMeasure 0 1).map
          (fun u ↦ (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm
            (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i u)))).map extPair := by
        rw [Measure.map_map hext_meas hsp_meas]; rfl
    _ = ((Measure.pi fun _ : Fin (r + 1) ↦ expMeasure 1).map dirichletNormalize).map extPair := by
        rw [TauCeti.Probability.map_tupleSpacings_orderStatistics_pi_uniformMeasure,
          TauCeti.Probability.dirichletMeasure_of_pos (fun _ ↦ zero_lt_one)]; rfl
    _ = _ := by
        rw [Measure.map_map hext_meas TauCeti.Probability.measurable_dirichletNormalize]
        refine Measure.map_congr ?_
        filter_upwards [hae_sum] with y hy
        simp only [Function.comp_apply, extPair, TauCeti.Probability.dirichletNormalize_apply,
          inf'_div_const y hy, sup'_div_const y hy]

private lemma extrema_eq_expRatio_rev_expOrderSpacings (r : ℕ) (y : Fin (r + 1) → ℝ) :
    ((Finset.univ.inf' Finset.univ_nonempty y) / ∑ i : Fin (r + 1), y i,
      (Finset.univ.sup' Finset.univ_nonempty y) / ∑ i : Fin (r + 1), y i) =
    (expMinSpacingRatio r (expOrderSpacings (r + 1) y ∘ Fin.rev),
      expMaxSpacingRatio r (expOrderSpacings (r + 1) y ∘ Fin.rev)) := by
  let z := expOrderSpacings (r + 1) y; let x := z ∘ Fin.rev
  have hord_eq : (fun i : Fin (r + 1) ↦ TauCeti.orderStatistic i y) =
      (rawExpSpacingsLinearEquiv (r + 1)).symm z := by
    rw [show z = rawExpSpacingsLinearEquiv (r + 1) (fun i ↦ TauCeti.orderStatistic i y) from
      expOrderSpacings_eq_rawExpSpacingsLinearEquiv (r + 1) y, LinearEquiv.symm_apply_apply]
  have hsum_y : ∑ i : Fin (r + 1), y i = ∑ i : Fin (r + 1), x i := by
    have hsort : ∑ i : Fin (r + 1), y i = ∑ i : Fin (r + 1), TauCeti.orderStatistic i y := by
      simp_rw [TauCeti.orderStatistic_def]
      exact (Fintype.sum_equiv (Tuple.sort y) _ y fun _ ↦ rfl).symm
    rw [hsort, hord_eq, sum_rawExpSpacingsLinearEquiv_symm]
    exact (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl).symm
  have hmin_y : Finset.univ.inf' Finset.univ_nonempty y = x (Fin.last r) / ((r + 1 : ℕ) : ℝ) := by
    rw [← TauCeti.orderStatistic_zero]
    have hz0 := congrFun hord_eq 0
    rw [rawExpSpacingsLinearEquiv_symm_apply, TauCeti.partialSumsLinearEquiv_apply,
      partialSum_succ_eq_sum_Iic, show Finset.Iic (0 : Fin (r + 1)) = {0} by ext j; simp,
      Finset.sum_singleton] at hz0
    simpa [x, Fin.rev_last] using hz0
  have hmax_y : Finset.univ.sup' Finset.univ_nonempty y =
      ∑ i : Fin (r + 1), x i / ((i.1 + 1 : ℕ) : ℝ) := by
    rw [← TauCeti.orderStatistic_last]
    have hzl := congrFun hord_eq (Fin.last r)
    rw [rawExpSpacingsLinearEquiv_symm_apply, TauCeti.partialSumsLinearEquiv_apply,
      partialSum_succ_eq_sum_Iic,
      show Finset.Iic (Fin.last r) = Finset.univ by ext j; simp [Fin.le_last]] at hzl
    rw [hzl]; refine (Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_).symm
    have hsub : r + 1 - (Fin.rev i).1 = i.1 + 1 := by
      have hi_le : i.1 ≤ r := Nat.lt_succ_iff.mp i.isLt; simp only [Fin.val_rev]; omega
    simp only [x, Function.comp_apply, Fin.revPerm_apply]; rw [hsub]
  rw [hsum_y, hmin_y, hmax_y, expMinSpacingRatio_def, expMaxSpacingRatio_def, div_div]

/-- **Sukhatme–Rényi ratio representation of uniform spacing extrema.** The joint distribution
of `(minUniformSpacing r, maxUniformSpacing r)` under i.i.d. unit-uniform coordinates equals
the joint distribution of `(expMinSpacingRatio r, expMaxSpacingRatio r)` under `r + 1` i.i.d.
unit-rate exponential coordinates. -/
theorem map_uniformSpacings_extrema_eq_expRatio (r : ℕ) :
    (Measure.pi fun _ : Fin r ↦ uniformMeasure 0 1).map
        (fun u ↦ (minUniformSpacing r u, maxUniformSpacing r u)) =
      (Measure.pi fun _ : Fin (r + 1) ↦ expMeasure 1).map
        (fun x ↦ (expMinSpacingRatio r x, expMaxSpacingRatio r x)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let ρ : Measure (Fin (r + 1) → ℝ) := Measure.pi fun _ : Fin (r + 1) ↦ expMeasure 1
  let revMap : (Fin (r + 1) → ℝ) → (Fin (r + 1) → ℝ) := fun z ↦ z ∘ Fin.rev
  have hrev_mp : MeasurePreserving revMap ρ ρ := by
    convert measurePreserving_piCongrLeft (fun _ : Fin (r + 1) ↦ expMeasure 1) Fin.revPerm using 1
    funext z i
    exact (MeasurableEquiv.piCongrLeft_apply_apply Fin.revPerm (β := fun _ ↦ ℝ) z
      (Fin.rev i) |>.symm).trans (by simp)
  have hratio_meas : Measurable
      (fun x : Fin (r + 1) → ℝ ↦ (expMinSpacingRatio r x, expMaxSpacingRatio r x)) := by fun_prop
  rw [map_uniformSpacings_extrema_eq_expExtremaRatio r]
  have heq : (fun y : Fin (r + 1) → ℝ ↦
      ((Finset.univ.inf' Finset.univ_nonempty y) / ∑ i : Fin (r + 1), y i,
        (Finset.univ.sup' Finset.univ_nonempty y) / ∑ i : Fin (r + 1), y i)) =
      ((fun x ↦ (expMinSpacingRatio r x, expMaxSpacingRatio r x)) ∘ revMap) ∘
        expOrderSpacings (r + 1) := funext (extrema_eq_expRatio_rev_expOrderSpacings r)
  rw [heq]
  change (ρ.map (((fun x ↦ (expMinSpacingRatio r x, expMaxSpacingRatio r x)) ∘ revMap) ∘
      expOrderSpacings (r + 1))) = _
  rw [← Measure.map_map (hratio_meas.comp hrev_mp.measurable) (measurable_expOrderSpacings (r + 1)),
    map_expOrderSpacings_pi_expMeasure (r + 1),
    ← Measure.map_map hratio_meas hrev_mp.measurable, hrev_mp.map_eq]

/-- At `r = 0` (no sample points), the sole uniform spacing is `1`, so the extrema pair has
Dirac law at `(1, 1)`. -/
theorem map_uniformSpacings_extrema_zero :
    (Measure.pi fun _ : Fin 0 ↦ uniformMeasure 0 1).map
        (fun u ↦ (minUniformSpacing 0 u, maxUniformSpacing 0 u)) = Measure.dirac (1, 1) := by
  rw [show (fun u : Fin 0 → ℝ ↦ (minUniformSpacing 0 u, maxUniformSpacing 0 u)) =
      fun _ ↦ (1, 1) by funext u; simp, Measure.map_const, measure_univ, one_smul]

/-- At `r = 0`, the exponential spacing-ratio pair is almost surely `(1, 1)`. -/
theorem map_expSpacingRatio_zero :
    (Measure.pi fun _ : Fin 1 ↦ expMeasure 1).map
        (fun x ↦ (expMinSpacingRatio 0 x, expMaxSpacingRatio 0 x)) = Measure.dirac (1, 1) := by
  rw [← map_uniformSpacings_extrema_eq_expRatio 0, map_uniformSpacings_extrema_zero]

/-- Marginal law of the minimum uniform spacing via the exponential ratio formula. -/
theorem map_minUniformSpacing_eq (r : ℕ) :
    (Measure.pi fun _ : Fin r ↦ uniformMeasure 0 1).map (minUniformSpacing r) =
      (Measure.pi fun _ : Fin (r + 1) ↦ expMeasure 1).map (expMinSpacingRatio r) := by
  have h := congrArg (Measure.map Prod.fst) (map_uniformSpacings_extrema_eq_expRatio r)
  rwa [Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map measurable_fst (by fun_prop)] at h

/-- Marginal law of the maximum uniform spacing via the exponential ratio formula. -/
theorem map_maxUniformSpacing_eq (r : ℕ) :
    (Measure.pi fun _ : Fin r ↦ uniformMeasure 0 1).map (maxUniformSpacing r) =
      (Measure.pi fun _ : Fin (r + 1) ↦ expMeasure 1).map (expMaxSpacingRatio r) := by
  have h := congrArg (Measure.map Prod.snd) (map_uniformSpacings_extrema_eq_expRatio r)
  rwa [Measure.map_map measurable_snd (by fun_prop),
    Measure.map_map measurable_snd (by fun_prop)] at h

section RandomVariables

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-- For an i.i.d. unit-rate exponential sequence `X : ℕ → Ω' → ℝ`, the `(r + 1)`-variable
exponential-ratio pair has the law of the uniform spacing extrema pair on `r` samples. -/
theorem hasLaw_expSpacingRatio_iid_expMeasure {X : ℕ → Ω' → ℝ} (hX_ind : iIndepFun X P')
    (hX_law : ∀ i, HasLaw (X i) (expMeasure 1) P') (r : ℕ) :
    HasLaw (fun ω' ↦ (expMinSpacingRatio r (fun i : Fin (r + 1) ↦ X i.1 ω'),
        expMaxSpacingRatio r (fun i : Fin (r + 1) ↦ X i.1 ω')))
      ((Measure.pi fun _ : Fin r ↦ uniformMeasure 0 1).map
        (fun u ↦ (minUniformSpacing r u, maxUniformSpacing r u))) P' :=
  HasLaw.fun_comp ⟨by fun_prop, (map_uniformSpacings_extrema_eq_expRatio r).symm⟩
    ((hX_ind.precomp Fin.val_injective).hasLaw_pi fun i ↦ hX_law i.1)

/-- Marginal `HasLaw` for the exponential minimum-spacing ratio of an i.i.d. sequence. -/
theorem hasLaw_expMinSpacingRatio_iid_expMeasure {X : ℕ → Ω' → ℝ} (hX_ind : iIndepFun X P')
    (hX_law : ∀ i, HasLaw (X i) (expMeasure 1) P') (r : ℕ) :
    HasLaw (fun ω' ↦ expMinSpacingRatio r (fun i : Fin (r + 1) ↦ X i.1 ω'))
      ((Measure.pi fun _ : Fin r ↦ uniformMeasure 0 1).map (minUniformSpacing r)) P' :=
  HasLaw.fun_comp
    ⟨(measurable_expMinSpacingRatio r).aemeasurable, (map_minUniformSpacing_eq r).symm⟩
    ((hX_ind.precomp Fin.val_injective).hasLaw_pi fun i ↦ hX_law i.1)

/-- Marginal `HasLaw` for the exponential maximum-spacing ratio of an i.i.d. sequence. -/
theorem hasLaw_expMaxSpacingRatio_iid_expMeasure {X : ℕ → Ω' → ℝ} (hX_ind : iIndepFun X P')
    (hX_law : ∀ i, HasLaw (X i) (expMeasure 1) P') (r : ℕ) :
    HasLaw (fun ω' ↦ expMaxSpacingRatio r (fun i : Fin (r + 1) ↦ X i.1 ω'))
      ((Measure.pi fun _ : Fin r ↦ uniformMeasure 0 1).map (maxUniformSpacing r)) P' :=
  HasLaw.fun_comp
    ⟨(measurable_expMaxSpacingRatio r).aemeasurable, (map_maxUniformSpacing_eq r).symm⟩
    ((hX_ind.precomp Fin.val_injective).hasLaw_pi fun i ↦ hX_law i.1)

/-- Explicit `Finset.range` expression for `expMinSpacingRatio` on a sequence `X : ℕ → ℝ`. -/
theorem expMinSpacingRatio_comp_val (r : ℕ) (X : ℕ → ℝ) :
    expMinSpacingRatio r (fun i : Fin (r + 1) ↦ X i.1) =
      X r / (((r + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (r + 1), X i) := by
  rw [expMinSpacingRatio_def, Fin.val_last, Fin.sum_univ_eq_sum_range]

/-- Explicit `Finset.range` expression for `expMaxSpacingRatio` on a sequence `X : ℕ → ℝ`. -/
theorem expMaxSpacingRatio_comp_val (r : ℕ) (X : ℕ → ℝ) :
    expMaxSpacingRatio r (fun i : Fin (r + 1) ↦ X i.1) =
      (∑ i ∈ Finset.range (r + 1), X i / ((i + 1 : ℕ) : ℝ)) /
        ∑ i ∈ Finset.range (r + 1), X i := by
  rw [expMaxSpacingRatio_def, Fin.sum_univ_eq_sum_range (fun i ↦ X i / ((i + 1 : ℕ) : ℝ)),
    Fin.sum_univ_eq_sum_range]

/-- `Finset.range` version of `hasLaw_expSpacingRatio_iid_expMeasure` for `X : ℕ → Ω' → ℝ`. -/
theorem hasLaw_expSpacingRatio_range_iid_expMeasure {X : ℕ → Ω' → ℝ} (hX_ind : iIndepFun X P')
    (hX_law : ∀ i, HasLaw (X i) (expMeasure 1) P') (r : ℕ) :
    HasLaw (fun ω' ↦ (X r ω' / (((r + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (r + 1), X i ω'),
        (∑ i ∈ Finset.range (r + 1), X i ω' / ((i + 1 : ℕ) : ℝ)) /
          ∑ i ∈ Finset.range (r + 1), X i ω'))
      ((Measure.pi fun _ : Fin r ↦ uniformMeasure 0 1).map
        (fun u ↦ (minUniformSpacing r u, maxUniformSpacing r u))) P' :=
  (hasLaw_expSpacingRatio_iid_expMeasure hX_ind hX_law r).congr (ae_of_all _ fun ω' ↦
    (Prod.ext (expMinSpacingRatio_comp_val r fun i ↦ X i ω')
      (expMaxSpacingRatio_comp_val r fun i ↦ X i ω')).symm)

/-- Joint `HasLaw` for the extrema of `r` i.i.d. unit-uniform variables via `X : ℕ → Ω' → ℝ`. -/
theorem hasLaw_uniformSpacings_extrema_iid_expMeasure {r : ℕ} {U : Fin r → Ω → ℝ}
    (hU_ind : iIndepFun U P) (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P)
    {X : ℕ → Ω' → ℝ} (hX_ind : iIndepFun X P') (hX_law : ∀ i, HasLaw (X i) (expMeasure 1) P') :
    HasLaw (fun ω ↦ (minUniformSpacing r (fun i ↦ U i ω), maxUniformSpacing r (fun i ↦ U i ω)))
      (P'.map fun ω' ↦ (X r ω' / (((r + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (r + 1), X i ω'),
        (∑ i ∈ Finset.range (r + 1), X i ω' / ((i + 1 : ℕ) : ℝ)) /
          ∑ i ∈ Finset.range (r + 1), X i ω')) P := by
  have hU_ext : HasLaw
      (fun ω ↦ (minUniformSpacing r (fun i ↦ U i ω), maxUniformSpacing r (fun i ↦ U i ω)))
      ((Measure.pi fun _ : Fin r ↦ uniformMeasure 0 1).map
        (fun u ↦ (minUniformSpacing r u, maxUniformSpacing r u))) P :=
    (hasLaw_map ((measurable_minUniformSpacing r).prodMk
      (measurable_maxUniformSpacing r)).aemeasurable).fun_comp (hU_ind.hasLaw_pi hU_law)
  exact ⟨hU_ext.aemeasurable,
    hU_ext.map_eq.trans (hasLaw_expSpacingRatio_range_iid_expMeasure hX_ind hX_law r).map_eq.symm⟩

/-- Identical distribution of uniform spacing extrema and exponential spacing ratios. -/
theorem identDistrib_uniformSpacings_extrema_expRatio {r : ℕ} {U : Fin r → Ω → ℝ}
    (hU_ind : iIndepFun U P) (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P)
    {X : ℕ → Ω' → ℝ} (hX_ind : iIndepFun X P') (hX_law : ∀ i, HasLaw (X i) (expMeasure 1) P') :
    IdentDistrib
      (fun ω ↦ (minUniformSpacing r (fun i ↦ U i ω), maxUniformSpacing r (fun i ↦ U i ω)))
      (fun ω' ↦ (X r ω' / (((r + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (r + 1), X i ω'),
        (∑ i ∈ Finset.range (r + 1), X i ω' / ((i + 1 : ℕ) : ℝ)) /
          ∑ i ∈ Finset.range (r + 1), X i ω')) P P' :=
  (hasLaw_uniformSpacings_extrema_iid_expMeasure hU_ind hU_law hX_ind hX_law).identDistrib
    (hasLaw_map (hasLaw_expSpacingRatio_range_iid_expMeasure hX_ind hX_law r).aemeasurable)

/-- Marginal `IdentDistrib` for the minimum uniform spacing and the exponential ratio formula. -/
theorem identDistrib_minUniformSpacing_expRatio {r : ℕ} {U : Fin r → Ω → ℝ}
    (hU_ind : iIndepFun U P) (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P)
    {X : ℕ → Ω' → ℝ} (hX_ind : iIndepFun X P') (hX_law : ∀ i, HasLaw (X i) (expMeasure 1) P') :
    IdentDistrib (fun ω ↦ minUniformSpacing r (fun i ↦ U i ω))
      (fun ω' ↦ X r ω' / (((r + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (r + 1), X i ω')) P P' :=
  (identDistrib_uniformSpacings_extrema_expRatio hU_ind hU_law hX_ind hX_law).comp measurable_fst

/-- Marginal `IdentDistrib` for the maximum uniform spacing and the exponential ratio formula. -/
theorem identDistrib_maxUniformSpacing_expRatio {r : ℕ} {U : Fin r → Ω → ℝ}
    (hU_ind : iIndepFun U P) (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P)
    {X : ℕ → Ω' → ℝ} (hX_ind : iIndepFun X P') (hX_law : ∀ i, HasLaw (X i) (expMeasure 1) P') :
    IdentDistrib (fun ω ↦ maxUniformSpacing r (fun i ↦ U i ω))
      (fun ω' ↦ (∑ i ∈ Finset.range (r + 1), X i ω' / ((i + 1 : ℕ) : ℝ)) /
        ∑ i ∈ Finset.range (r + 1), X i ω') P P' :=
  (identDistrib_uniformSpacings_extrema_expRatio hU_ind hU_law hX_ind hX_law).comp measurable_snd

/-- Marginal `HasLaw` for the minimum uniform spacing via `X : ℕ → Ω' → ℝ`. -/
theorem hasLaw_minUniformSpacing_iid_expMeasure {r : ℕ} {U : Fin r → Ω → ℝ}
    (hU_ind : iIndepFun U P) (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P)
    {X : ℕ → Ω' → ℝ} (hX_ind : iIndepFun X P') (hX_law : ∀ i, HasLaw (X i) (expMeasure 1) P') :
    HasLaw (fun ω ↦ minUniformSpacing r (fun i ↦ U i ω))
      (P'.map fun ω' ↦ X r ω' / (((r + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (r + 1), X i ω')) P :=
  ⟨(identDistrib_minUniformSpacing_expRatio hU_ind hU_law hX_ind hX_law).aemeasurable_fst,
    (identDistrib_minUniformSpacing_expRatio hU_ind hU_law hX_ind hX_law).map_eq⟩

/-- Marginal `HasLaw` for the maximum uniform spacing via `X : ℕ → Ω' → ℝ`. -/
theorem hasLaw_maxUniformSpacing_iid_expMeasure {r : ℕ} {U : Fin r → Ω → ℝ}
    (hU_ind : iIndepFun U P) (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P)
    {X : ℕ → Ω' → ℝ} (hX_ind : iIndepFun X P') (hX_law : ∀ i, HasLaw (X i) (expMeasure 1) P') :
    HasLaw (fun ω ↦ maxUniformSpacing r (fun i ↦ U i ω))
      (P'.map fun ω' ↦ (∑ i ∈ Finset.range (r + 1), X i ω' / ((i + 1 : ℕ) : ℝ)) /
        ∑ i ∈ Finset.range (r + 1), X i ω') P :=
  ⟨(identDistrib_maxUniformSpacing_expRatio hU_ind hU_law hX_ind hX_law).aemeasurable_fst,
    (identDistrib_maxUniformSpacing_expRatio hU_ind hU_law hX_ind hX_law).map_eq⟩

end RandomVariables
end UniformSpacingsExtrema
end Papers.arxiv_2309_10721
