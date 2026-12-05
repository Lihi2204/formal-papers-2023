module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Arpino, Daniil Dmitriev, Nicolo
   Grometto, "Greedy Heuristics and Linear Relaxations for the Random Hitting Set Problem",
   arXiv:2305.05565 (v1), https://arxiv.org/abs/2305.05565v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MomentEfronStein
public import Papers.arxiv_2305_05565.Defs

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Statistics.Resampling.Jackknife
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Multiplicative Chernoff, Variance Tensorization, and Maximum-Degree Concentration

Concentration inequalities, variance tensorization, and maximum-column-degree variance and
Chebyshev deviation bounds for the Bernoulli random hitting set problem:

- **Multiplicative Chernoff upper tail**: `exp (-δ ^ 2 * μ / (2 + δ))` upper-tail bound for sums
  of mutually independent `{0, 1}`-valued random variables and `Bin(m, p)` specializations.
- **Tensorization of variance**: coordinate slice variance `coordSliceVar` and Efron--Stein
  variance tensorization on `Measure.pi` and for general independent coordinates.
- **Maximum-degree concentration**: sharp entrywise Efron--Stein variance bound
  `Var[dMax] ≤ (1 - p) * expectedDMax m n p ≤ expectedDMax m n p` and Chebyshev tail bounds
  `(1 - p) * expectedDMax m n p / t ^ 2` and `expectedDMax m n p / t ^ 2`.

## Main declarations

- `Papers.arxiv_2305_05565.measureReal_sum_ge_one_add_mul_le_exp_div_two_add`,
  `Papers.arxiv_2305_05565.measureReal_ge_one_add_mul_le_exp_div_two_add_of_hasLaw_binomial`,
  `Papers.arxiv_2305_05565.binomial_real_ge_one_add_mul_le_exp_div_two_add`
- `Papers.arxiv_2305_05565.coordSliceVar`,
  `Papers.arxiv_2305_05565.variance_pi_le_sum_integral_variance`,
  `Papers.arxiv_2305_05565.variance_pi_le_efronSteinVPlus`,
  `Papers.arxiv_2305_05565.variance_comp_le_integral_sum_coordSliceVar`
- `Papers.arxiv_2305_05565.variance_dMax_le_one_sub_mul_expectedDMax`,
  `Papers.arxiv_2305_05565.variance_dMax_le_expectedDMax`,
  `Papers.arxiv_2305_05565.measureReal_abs_dMax_sub_expectedDMax_gt_le_one_sub`,
  `Papers.arxiv_2305_05565.measureReal_abs_dMax_sub_expectedDMax_gt_le`

## Source correspondence

- `arXiv:2305.05565v1`, Appendix A.

## Formalization Notes

- In `arXiv:2305.05565v1`, Appendix A, the stated upper
  bound `m * p / t ^ 2` on `ℙ(|d_max - 𝔼[d_max]| > t)` does not hold in general (see
  `Papers/arxiv_2305_05565/DMaxCounterexamples.lean`). Entrywise Efron--Stein tensorization
  yields `Var[d_max] ≤ (1 - p) * 𝔼[d_max] ≤ 𝔼[d_max]` (`variance_dMax_le_expectedDMax`) and the
  repaired Chebyshev bound `𝔼[d_max] / t ^ 2` (`measureReal_abs_dMax_sub_expectedDMax_gt_le`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

/-! ### Section 1: Multiplicative Chernoff Upper Tail -/

section Chernoff

/-- Upper-tail multiplicative Chernoff inequality for a finite sum of mutually independent
`{0, 1}`-valued random variables: for `δ > 0` and `μ = ∫ ω, (∑ i, X i ω) ∂P`,
`P.real {ω | (1 + δ) * μ ≤ ∑ i, X i ω} ≤ exp (-δ ^ 2 * μ / (2 + δ))`. -/
theorem measureReal_sum_ge_one_add_mul_le_exp_div_two_add
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {X : ι → Ω → ℝ} {δ : ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) (hδ : 0 < δ) :
    P.real {ω | (1 + δ) * (∫ ω', (∑ i, X i ω') ∂P) ≤ ∑ i, X i ω} ≤
      Real.exp (-δ ^ 2 * (∫ ω', (∑ i, X i ω') ∂P) / (2 + δ)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hIcc : ∀ i ∈ (Finset.univ : Finset ι), ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ (h01 i).mono fun _ hω ↦ by rcases hω with h0 | h1 <;> simp [*]
  have hXi : ∀ i : ι, Integrable (X i) P :=
    fun i ↦ Integrable.of_mem_Icc 0 1 (hX i) (hIcc i (Finset.mem_univ i))
  have hsum_eq : (∫ ω', (∑ i, X i ω') ∂P) = ∑ i, ∫ ω', X i ω' ∂P :=
    integral_finsetSum Finset.univ fun i _ ↦ hXi i
  rw [hsum_eq]
  refine (hindep.measureReal_sum_ge_one_add_mul_le_exp (s := Finset.univ)
    (fun i _ ↦ hX i) hIcc hδ.le).trans ?_
  set μ : ℝ := ∑ i, ∫ ω', X i ω' ∂P
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i _ ↦
    integral_nonneg_of_ae ((hIcc i (Finset.mem_univ i)).mono fun _ hω ↦ hω.1)
  have hdiv : μ * δ ^ 2 / (2 + δ) ≤ μ * δ ^ 2 / (2 + 2 * δ / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(μ * δ ^ 2 / (2 + 2 * δ / 3)) = -μ * δ ^ 2 / (2 + 2 * δ / 3) := by ring
  have h2 : -(μ * δ ^ 2 / (2 + δ)) = -δ ^ 2 * μ / (2 + δ) := by ring
  linarith

/-- Upper-tail multiplicative Chernoff bound `exp (-δ ^ 2 * (m * p) / (2 + δ))` for any `ℕ`-valued
random variable with law `Bin(m, p)` (`0 < δ`). -/
theorem measureReal_ge_one_add_mul_le_exp_div_two_add_of_hasLaw_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℕ} {m : ℕ} {p : unitInterval}
    {δ : ℝ} (hY : HasLaw Y Bin(m, p) P) (hδ : 0 < δ) :
    P.real {ω | (1 + δ) * ((m : ℝ) * (p : ℝ)) ≤ (Y ω : ℝ)} ≤
      Real.exp (-δ ^ 2 * ((m : ℝ) * (p : ℝ)) / (2 + δ)) := by
  have heq : (m : ℝ) * (p : ℝ) = (p : ℝ) * m := mul_comm _ _
  rw [heq]
  refine (ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial hY hδ.le).trans ?_
  have hμ : 0 ≤ (p : ℝ) * m := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg m)
  have hdiv : ((p : ℝ) * m) * δ ^ 2 / (2 + δ) ≤ ((p : ℝ) * m) * δ ^ 2 / (2 + 2 * δ / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(((p : ℝ) * m) * δ ^ 2 / (2 + 2 * δ / 3)) =
      -((p : ℝ) * m) * δ ^ 2 / (2 + 2 * δ / 3) := by ring
  have h2 : -(((p : ℝ) * m) * δ ^ 2 / (2 + δ)) = -δ ^ 2 * ((p : ℝ) * m) / (2 + δ) := by ring
  linarith

/-- Upper-tail multiplicative Chernoff bound `exp (-δ ^ 2 * (m * p) / (2 + δ))` directly on
`Bin(m, p)` (`0 < δ`). -/
theorem binomial_real_ge_one_add_mul_le_exp_div_two_add (m : ℕ) (p : unitInterval) {δ : ℝ}
    (hδ : 0 < δ) :
    Bin(m, p).real {k : ℕ | (1 + δ) * ((m : ℝ) * (p : ℝ)) ≤ (k : ℝ)} ≤
      Real.exp (-δ ^ 2 * ((m : ℝ) * (p : ℝ)) / (2 + δ)) :=
  measureReal_ge_one_add_mul_le_exp_div_two_add_of_hasLaw_binomial HasLaw.id hδ

end Chernoff

/-! ### Section 2: Tensorization of Variance -/

section Tensorization

/-- Coordinate slice variance `Var_i f(x) = Var[ω ↦ f (Function.update x i (X i ω)); P]` with all
coordinates other than `i` frozen at `x`. -/
noncomputable def coordSliceVar {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {α : ι → Type*} (X : ∀ i, Ω → α i) (P : Measure Ω) (f : (∀ i, α i) → ℝ)
    (i : ι) (x : ∀ i, α i) : ℝ :=
  Var[fun ω ↦ f (Function.update x i (X i ω)); P]

theorem coordSliceVar_def {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {α : ι → Type*} (X : ∀ i, Ω → α i) (P : Measure Ω) (f : (∀ i, α i) → ℝ) :
    coordSliceVar X P f = fun i x ↦ Var[fun ω ↦ f (Function.update x i (X i ω)); P] := by
  rfl

@[simp, grind =]
theorem coordSliceVar_apply {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {α : ι → Type*} (X : ∀ i, Ω → α i) (P : Measure Ω) (f : (∀ i, α i) → ℝ)
    (i : ι) (x : ∀ i, α i) :
    coordSliceVar X P f i x = Var[fun ω ↦ f (Function.update x i (X i ω)); P] := by
  rfl

/-- Product-measure Efron--Stein variance tensorization: for measurable `f ∈ L^2(Measure.pi μ)`,
`Var[f; Measure.pi μ] ≤ ∑ i, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂Measure.pi μ`. -/
theorem variance_pi_le_sum_integral_variance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 (Measure.pi μ)) :
    Var[f; Measure.pi μ] ≤
      ∑ i : ι, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂Measure.pi μ :=
  ProbabilityTheory.variance_pi_le_sum_integral_variance_update μ hf hf2

private lemma variance_eq_integral_posPart_sq_local {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → ℝ} (hg : MemLp g 2 ν) :
    Var[g; ν] = ∫ x, ∫ y, (max (g x - g y) 0) ^ 2 ∂ν ∂ν := by
  have hprod := TauCeti.integral_norm_sub_sq_prod hg
  simp only [probReal_univ, one_mul, Real.norm_eq_abs, sq_abs] at hprod
  have hvar : Var[g; ν] = ∫ x, (g x) ^ 2 ∂ν - (∫ x, g x ∂ν) ^ 2 := by
    rw [variance_eq_sub hg]; rfl
  have hsub : MemLp (fun z : α × α ↦ g z.1 - g z.2) 2 (ν.prod ν) :=
    (hg.comp_fst ν).sub (hg.comp_snd ν)
  have hpos_int : Integrable (fun z : α × α ↦ (max (g z.1 - g z.2) 0) ^ 2) (ν.prod ν) := by
    refine (show Integrable (fun z : α × α ↦ (g z.1 - g z.2) ^ 2) (ν.prod ν) by
      simpa using hsub.integrable_sq).mono'
      ((hsub.aestronglyMeasurable.sup aestronglyMeasurable_const).pow 2)
      (ae_of_all _ fun z ↦ ?_)
    change ‖(max (g z.1 - g z.2) 0) ^ 2‖ ≤ (g z.1 - g z.2) ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total 0 (g z.1 - g z.2) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
  have hpos_swap : Integrable (fun z : α × α ↦ (max (g z.2 - g z.1) 0) ^ 2) (ν.prod ν) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hpos_int
  have hswap : ∫ z : α × α, (max (g z.2 - g z.1) 0) ^ 2 ∂(ν.prod ν) =
      ∫ z : α × α, (max (g z.1 - g z.2) 0) ^ 2 ∂(ν.prod ν) :=
    Measure.measurePreserving_swap.integral_comp' (f := MeasurableEquiv.prodComm)
      (fun z ↦ (max (g z.1 - g z.2) 0) ^ 2)
  have hsplit : ∀ a b : ℝ, (a - b) ^ 2 = (max (a - b) 0) ^ 2 + (max (b - a) 0) ^ 2 := fun a b ↦ by
    rcases le_total b a with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  have h2 : 2 * Var[g; ν] = 2 * ∫ z : α × α, (max (g z.1 - g z.2) 0) ^ 2 ∂(ν.prod ν) := by
    rw [hvar, ← hprod]
    simp_rw [hsplit]
    rw [integral_add hpos_int hpos_swap, hswap]; ring
  rw [← integral_prod _ hpos_int]
  linarith

/-- Positive-part Efron--Stein variance bound on `Measure.pi μ`: for measurable
`f ∈ L^2(Measure.pi μ)`, `Var[f; Measure.pi μ] ≤ ∫ x, efronSteinVPlus μ f x ∂Measure.pi μ`. -/
theorem variance_pi_le_efronSteinVPlus {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 (Measure.pi μ)) :
    Var[f; Measure.pi μ] ≤ ∫ x, efronSteinVPlus μ f x ∂Measure.pi μ := by
  set P := Measure.pi μ
  have hcoord_int : ∀ i : ι, Integrable
      (fun x ↦ ∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂(μ i)) P := fun i ↦ by
    have hmp := TauCeti.measurePreserving_update_prod_pi μ i
    have hsub : MemLp (fun q : (∀ j, α j) × α i ↦ f q.1 - f (Function.update q.1 i q.2)) 2
        (P.prod (μ i)) := (hf2.comp_fst (μ i)).sub (hf2.comp_measurePreserving hmp)
    refine ((show Integrable (fun q : (∀ j, α j) × α i ↦
        (f q.1 - f (Function.update q.1 i q.2)) ^ 2) (P.prod (μ i)) by
      simpa using hsub.integrable_sq).mono'
      ((hsub.aestronglyMeasurable.sup aestronglyMeasurable_const).pow 2)
      (ae_of_all _ fun q ↦ ?_)).integral_prod_left
    change ‖(max (f q.1 - f (Function.update q.1 i q.2)) 0) ^ 2‖ ≤
      (f q.1 - f (Function.update q.1 i q.2)) ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total 0 (f q.1 - f (Function.update q.1 i q.2)) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
  refine (variance_pi_le_sum_integral_variance μ hf hf2).trans_eq ?_
  have hterm : ∀ i : ι, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂P =
      ∫ x, ∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂(μ i) ∂P := fun i ↦ by
    have hae : ∀ᵐ x ∂P, Var[fun y ↦ f (Function.update x i y); μ i] =
        ∫ y₁, ∫ y₂,
          (max (f (Function.update x i y₁) - f (Function.update x i y₂)) 0) ^ 2
            ∂(μ i) ∂(μ i) :=
      (TauCeti.ae_memLp_pi_update μ i hf2).mono fun _ hx ↦ variance_eq_integral_posPart_sq_local hx
    rw [integral_congr_ae hae]
    have hpi := TauCeti.integral_integral_update_pi μ i (hcoord_int i)
    simp only [Function.update_idem] at hpi
    exact hpi
  have hsum :
      (∑ i : ι, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂Measure.pi μ) =
        ∑ i : ι, ∫ x, ∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂(μ i) ∂Measure.pi μ :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum, efronSteinVPlus_def]
  exact (integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i).symm

/-- Variance tensorization for functions of mutually independent random variables:
`Var[ω ↦ f (fun i ↦ X i ω); P] ≤ ∫ ω, (∑ i, coordSliceVar X P f i (fun j ↦ X j ω)) ∂P`. -/
theorem variance_comp_le_integral_sum_coordSliceVar
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {P : Measure Ω} {X : ∀ i, Ω → α i}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) {f : (∀ i, α i) → ℝ}
    (hf : Measurable f) (hf2 : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 P) :
    Var[fun ω ↦ f (fun i ↦ X i ω); P] ≤
      ∫ ω, (∑ i : ι, coordSliceVar X P f i (fun j ↦ X j ω)) ∂P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let μ : ∀ i, Measure (α i) := fun i ↦ P.map (X i)
  have _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  let Φ : Ω → ∀ i, α i := fun ω i ↦ X i ω
  have hΦ : Measurable Φ := Measurable.of_eval hX
  have hmap_pi : P.map Φ = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX i).aemeasurable).mp hindep
  have hmp : MeasurePreserving Φ P (Measure.pi μ) := ⟨hΦ, hmap_pi⟩
  have hf2_pi : MemLp f 2 (Measure.pi μ) := by
    rw [← hmap_pi]
    exact (memLp_map_measure_iff hf.aestronglyMeasurable hΦ.aemeasurable).mpr hf2
  have hvar_eq : Var[fun ω ↦ f (Φ ω); P] = Var[f; Measure.pi μ] :=
    hmp.variance_fun_comp hf.aemeasurable
  have hslice_eq : ∀ (i : ι) (x : ∀ j, α j),
      coordSliceVar X P f i x = Var[fun y ↦ f (Function.update x i y); μ i] := fun i x ↦ by
    have hupd_meas : Measurable (fun y : α i ↦ f (Function.update x i y)) :=
      hf.comp (measurable_update'.comp (measurable_const.prodMk measurable_id))
    rw [coordSliceVar_apply]
    exact (variance_map hupd_meas.aemeasurable (hX i).aemeasurable).symm
  rw [hvar_eq]
  refine (variance_pi_le_sum_integral_variance μ hf hf2_pi).trans_eq ?_
  have hint : ∀ i : ι, Integrable (fun x ↦ coordSliceVar X P f i x) (Measure.pi μ) := fun i ↦ by
    simp_rw [hslice_eq i]
    exact ProbabilityTheory.integrable_variance_update μ hf2_pi i
  have hsum_int : Integrable (fun x ↦ ∑ i : ι, coordSliceVar X P f i x) (Measure.pi μ) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint i
  have hint_comp :
      ∫ ω, (∑ i : ι, coordSliceVar X P f i (Φ ω)) ∂P =
        ∫ x, (∑ i : ι, coordSliceVar X P f i x) ∂Measure.pi μ := by
    simpa [Function.comp_def] using hmp.hasLaw.integral_comp hsum_int.aestronglyMeasurable
  calc
    (∑ i : ι, ∫ x, Var[fun y ↦ f (Function.update x i y); μ i] ∂Measure.pi μ)
      = ∑ i : ι, ∫ x, coordSliceVar X P f i x ∂Measure.pi μ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [hslice_eq i]
    _ = ∫ x, (∑ i : ι, coordSliceVar X P f i x) ∂Measure.pi μ :=
          (integral_finsetSum Finset.univ fun i _ ↦ hint i).symm
    _ = ∫ ω, (∑ i : ι, coordSliceVar X P f i (Φ ω)) ∂P := hint_comp.symm

end Tensorization

/-! ### Section 3: Maximum-Degree Variance and Chebyshev Concentration -/

section MaxDegreeConcentration

private def matOfUncurry {m n : ℕ} (g : Fin m × Fin n → Fin 2) :
    Matrix (Fin m) (Fin n) (Fin 2) :=
  Matrix.of fun i j ↦ g (i, j)

private lemma colDeg_matOfUncurry_update_ne {m n : ℕ} (g : Fin m × Fin n → Fin 2)
    (r : Fin m) {c j : Fin n} (hj : j ≠ c) (y : Fin 2) :
    colDeg (matOfUncurry (Function.update g (r, c) y)) j = colDeg (matOfUncurry g) j := by
  rw [colDeg_def, colDeg_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : (i, j) ≠ (r, c) := fun h ↦ hj (Prod.mk.inj h).2
  simp [matOfUncurry, Function.update_of_ne hne]

private lemma dMax_matOfUncurry_le_update_one {m n : ℕ} (g : Fin m × Fin n → Fin 2)
    (ij : Fin m × Fin n) :
    dMax (matOfUncurry g) ≤ dMax (matOfUncurry (Function.update g ij 1)) := by
  rw [dMax_le_iff]
  intro j
  refine le_trans ?_ (colDeg_le_dMax (matOfUncurry (Function.update g ij 1)) j)
  rw [colDeg_def, colDeg_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h : (i, j) = ij
  · subst h
    have hlt : (g (i, j)).val < 2 := (g (i, j)).isLt
    simp only [matOfUncurry, Matrix.of_apply, Function.update_self, Fin.val_one]
    omega
  · simp [matOfUncurry, Function.update_of_ne h]

private lemma dMax_matOfUncurry_le_update_zero_add_one {m n : ℕ} (g : Fin m × Fin n → Fin 2)
    (ij : Fin m × Fin n) :
    dMax (matOfUncurry g) ≤ dMax (matOfUncurry (Function.update g ij 0)) + 1 := by
  rw [dMax_le_iff]
  intro j
  by_cases hj : j = ij.2
  · subst hj
    have hcol : colDeg (matOfUncurry g) ij.2 ≤
        colDeg (matOfUncurry (Function.update g ij 0)) ij.2 + 1 := by
      rw [colDeg_def, colDeg_def, ← Finset.sum_erase_add _ _ (Finset.mem_univ ij.1),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ ij.1)]
      have herase : ∑ x ∈ Finset.univ.erase ij.1, (matOfUncurry g x ij.2).val =
          ∑ x ∈ Finset.univ.erase ij.1,
            (matOfUncurry (Function.update g ij 0) x ij.2).val := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : (i, ij.2) ≠ ij := fun h ↦ (Finset.mem_erase.mp hi).1 (congrArg Prod.fst h)
        simp [matOfUncurry, Function.update_of_ne hne]
      have hlt : (matOfUncurry g ij.1 ij.2).val < 2 := (matOfUncurry g ij.1 ij.2).isLt
      omega
    exact hcol.trans (Nat.add_le_add_right (colDeg_le_dMax _ _) 1)
  · rw [← colDeg_matOfUncurry_update_ne g ij.1 hj 0]
    exact (colDeg_le_dMax _ j).trans (Nat.le_succ _)

private lemma efronSteinVPlus_dMax_le {m n : ℕ} (p : unitInterval)
    (g : Fin m × Fin n → Fin 2) :
    efronSteinVPlus (fun _ : Fin m × Fin n ↦ Ber((1 : Fin 2), 0, p))
        (fun h ↦ (dMax (matOfUncurry h) : ℝ)) g ≤
      (1 - (p : ℝ)) * (dMax (matOfUncurry g) : ℝ) := by
  let f : (Fin m × Fin n → Fin 2) → ℝ := fun h ↦ (dMax (matOfUncurry h) : ℝ)
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
  rw [efronSteinVPlus_apply]
  have hint_eq : ∀ ij : Fin m × Fin n,
      (∫ y, (max (f g - f (Function.update g ij y)) 0) ^ 2 ∂Ber((1 : Fin 2), 0, p)) =
        (1 - (p : ℝ)) * (max (f g - f (Function.update g ij 0)) 0) ^ 2 := fun ij ↦ by
    rw [integral_bernoulliMeasure]
    have h1 : max (f g - f (Function.update g ij (1 : Fin 2))) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr (dMax_matOfUncurry_le_update_one g ij)))
    simp only [smul_eq_mul, h1, zero_pow two_ne_zero, mul_zero, zero_add]
  dsimp only [f] at hint_eq
  simp only [hint_eq]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hp1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨c₀, hc₀⟩ := exists_colDeg_eq_dMax (matOfUncurry g) hn
    rw [Fintype.sum_prod_type_right]
    have hother : ∀ c : Fin n, c ≠ c₀ →
        (∑ r : Fin m, (max (f g - f (Function.update g (r, c) 0)) 0) ^ 2) = 0 := fun c hc ↦ by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hle : dMax (matOfUncurry g) ≤ dMax (matOfUncurry (Function.update g (r, c) 0)) := by
        rw [← hc₀, ← colDeg_matOfUncurry_update_ne g r hc.symm 0]
        exact colDeg_le_dMax _ c₀
      rw [max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hle)), zero_pow two_ne_zero]
    rw [Finset.sum_eq_single c₀ (fun c _ hc ↦ hother c hc)
      (fun h ↦ (h (Finset.mem_univ c₀)).elim)]
    rw [← hc₀, colDeg_def, Nat.cast_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have h01 : g (r, c₀) = 0 ∨ g (r, c₀) = 1 := by
      have hlt : (g (r, c₀)).val < 2 := (g (r, c₀)).isLt
      omega
    rcases h01 with h | h
    · have hupd : Function.update g (r, c₀) 0 = g := by
        rw [← h]; exact Function.update_eq_self (r, c₀) g
      simp [matOfUncurry, h, hupd]
    · have hle1 : (dMax (matOfUncurry g) : ℝ) -
          (dMax (matOfUncurry (Function.update g (r, c₀) 0)) : ℝ) ≤ 1 := by
        have hcast : (dMax (matOfUncurry g) : ℝ) ≤
            (dMax (matOfUncurry (Function.update g (r, c₀) 0)) : ℝ) + 1 := by
          exact_mod_cast dMax_matOfUncurry_le_update_zero_add_one g (r, c₀)
        linarith
      have hm_le : max ((dMax (matOfUncurry g) : ℝ) -
          (dMax (matOfUncurry (Function.update g (r, c₀) 0)) : ℝ)) 0 ≤ 1 :=
        max_le hle1 zero_le_one
      have hm_nn : 0 ≤ max ((dMax (matOfUncurry g) : ℝ) -
          (dMax (matOfUncurry (Function.update g (r, c₀) 0)) : ℝ)) 0 := le_max_right _ _
      have hval : ((matOfUncurry g r c₀).val : ℝ) = 1 := by simp [matOfUncurry, h]
      rw [hval]
      exact pow_le_one₀ hm_nn hm_le

/-- Sharp entrywise Efron--Stein variance bound on the maximum column degree:
`Var[dMax; bernoulliMatrixMeasure m n p] ≤ (1 - p) * expectedDMax m n p`. -/
theorem variance_dMax_le_one_sub_mul_expectedDMax (m n : ℕ) (p : unitInterval) :
    Var[fun A ↦ (dMax A : ℝ); bernoulliMatrixMeasure m n p] ≤
      (1 - (p : ℝ)) * expectedDMax m n p := by
  let μ : Fin m × Fin n → Measure (Fin 2) := fun _ ↦ Ber((1 : Fin 2), 0, p)
  let Φ : Matrix (Fin m) (Fin n) (Fin 2) → (Fin m × Fin n → Fin 2) := fun A ij ↦ A ij.1 ij.2
  have hΦ_meas : Measurable Φ := Measurable.of_discrete
  have hmap : (bernoulliMatrixMeasure m n p).map Φ = Measure.pi μ := by
    have hind := iIndepFun_entry m n p
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun _ ↦ Measurable.of_discrete.aemeasurable)] at hind
    refine hind.trans ?_
    congr 1; ext ij : 1; exact (hasLaw_entry m n p ij.1 ij.2).map_eq
  have hmp : MeasurePreserving Φ (bernoulliMatrixMeasure m n p) (Measure.pi μ) :=
    ⟨hΦ_meas, hmap⟩
  let f : (Fin m × Fin n → Fin 2) → ℝ := fun g ↦ (dMax (matOfUncurry g) : ℝ)
  have hf_comp : (fun A ↦ f (Φ A)) = fun A ↦ (dMax A : ℝ) := by
    ext A; rfl
  have hf2 : MemLp f 2 (Measure.pi μ) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      Integrable.of_finite
  have hint_eq :
      ∫ A, f (Φ A) ∂bernoulliMatrixMeasure m n p = ∫ g, f g ∂Measure.pi μ := by
    simpa [Function.comp_def] using
      hmp.hasLaw.integral_comp (Measurable.of_discrete : Measurable f).aestronglyMeasurable
  rw [← hf_comp, hmp.variance_fun_comp Measurable.of_discrete.aemeasurable]
  refine (variance_pi_le_efronSteinVPlus μ Measurable.of_discrete hf2).trans ?_
  calc
    (∫ g, efronSteinVPlus μ f g ∂Measure.pi μ)
      ≤ ∫ g, (1 - (p : ℝ)) * f g ∂Measure.pi μ :=
        integral_mono Integrable.of_finite Integrable.of_finite (efronSteinVPlus_dMax_le p)
    _ = (1 - (p : ℝ)) * ∫ g, f g ∂Measure.pi μ := integral_const_mul _ _
    _ = (1 - (p : ℝ)) * expectedDMax m n p := by
        rw [← hint_eq, hf_comp, expectedDMax_def]

/-- Entrywise Efron--Stein variance bound `Var[dMax] ≤ expectedDMax m n p`. -/
theorem variance_dMax_le_expectedDMax (m n : ℕ) (p : unitInterval) :
    Var[fun A ↦ (dMax A : ℝ); bernoulliMatrixMeasure m n p] ≤ expectedDMax m n p :=
  (variance_dMax_le_one_sub_mul_expectedDMax m n p).trans
    (mul_le_of_le_one_left (expectedDMax_nonneg m n p)
      (sub_le_self 1 (unitInterval.nonneg p)))

/-- Strengthened Chebyshev deviation bound `(1 - p) * expectedDMax m n p / t ^ 2` for `dMax`. -/
theorem measureReal_abs_dMax_sub_expectedDMax_gt_le_one_sub (m n : ℕ) (p : unitInterval)
    {t : ℝ} (ht : 0 < t) :
    (bernoulliMatrixMeasure m n p).real {A | t < |(dMax A : ℝ) - expectedDMax m n p|} ≤
      (1 - (p : ℝ)) * expectedDMax m n p / t ^ 2 := by
  have hmem : MemLp (fun A ↦ (dMax A : ℝ)) 2 (bernoulliMatrixMeasure m n p) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      Integrable.of_finite
  have hcheb := meas_ge_le_variance_div_sq hmem ht
  rw [← expectedDMax_def] at hcheb
  have hsub :
      {A : Matrix (Fin m) (Fin n) (Fin 2) | t < |(dMax A : ℝ) - expectedDMax m n p|} ⊆
      {A : Matrix (Fin m) (Fin n) (Fin 2) | t ≤ |(dMax A : ℝ) - expectedDMax m n p|} :=
    fun _ hA ↦ le_of_lt (by simpa using hA)
  have hreal : (bernoulliMatrixMeasure m n p).real
      {A | t < |(dMax A : ℝ) - expectedDMax m n p|} ≤
      Var[fun A ↦ (dMax A : ℝ); bernoulliMatrixMeasure m n p] / t ^ 2 := by
    refine (measureReal_mono hsub).trans ?_
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg t)))
  exact hreal.trans (div_le_div_of_nonneg_right
    (variance_dMax_le_one_sub_mul_expectedDMax m n p) (sq_nonneg t))

/-- Repaired Chebyshev concentration bound for `dMax`: for all `m n : ℕ`, `p : unitInterval`, and
`t > 0`, `(bernoulliMatrixMeasure m n p).real {A | t < |dMax A - expectedDMax m n p|} ≤
  expectedDMax m n p / t ^ 2`. -/
theorem measureReal_abs_dMax_sub_expectedDMax_gt_le (m n : ℕ) (p : unitInterval)
    {t : ℝ} (ht : 0 < t) :
    (bernoulliMatrixMeasure m n p).real {A | t < |(dMax A : ℝ) - expectedDMax m n p|} ≤
      expectedDMax m n p / t ^ 2 :=
  (measureReal_abs_dMax_sub_expectedDMax_gt_le_one_sub m n p ht).trans
    (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (expectedDMax_nonneg m n p) (sub_le_self 1 (unitInterval.nonneg p)))
      (sq_nonneg t))

end MaxDegreeConcentration

end Papers.arxiv_2305_05565
