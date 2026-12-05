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

public import Papers.arxiv_2304_04657.ContractiveIterations

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Multiplicative Perpetuity Counterexample and Affine Repair (`Remark 3`)

This module formalizes Section 2, `Remark 3` (`\label{honig}`, lines 455–497) of Györfi, Lovas,
and Rásonyi, *On the strong stability of ergodic iterations* (`arXiv:2304.04657`) under standard
Lean axioms:

- Explicit i.i.d. process `remark3Drive` with $\mathbb{P}(Z_0 = e^{-2}) = 2/3$ and
  $\mathbb{P}(Z_0 = e^2) = 1/3$, satisfying $\mathbb{E}[\log Z_0] = -2/3 < 0$ and
  $\mathbb{E}[Z_1] = \frac{2}{3} e^{-2} + \frac{1}{3} e^2 > 1$ (`remark3_drive_properties`).
- Strong stability and exponential expectation divergence $\mathbb{E}[X_n(v)] \to \infty$ ($v > 0$)
  for the linear iteration $X_{n+1} = Z_{n+1} X_n$
  (`remark3_linear_stronglyStable_and_integral_div`).
- Counterexample to the literal conclusion $\mathbb{E}[V^*] = \infty$ for $X_{n+1} = Z_{n+1} X_n$
  (`remark3_linear_witness_ae_zero_and_integrable`), showing $V^* = 0$ a.s., together with the
  sharp affine perpetuity repair $X_{n+1} = Z_{n+1} X_n + 1$
  (`remark3_affine_stronglyStable_and_not_integrable_witness`) satisfying Proposition 1 with
  $\neg \mathrm{Integrable}\; V^*$.

## Main declarations

- `Papers.arxiv_2304_04657.remark3Marginal`, `Papers.arxiv_2304_04657.remark3Prob`,
  `Papers.arxiv_2304_04657.remark3Drive`, `Papers.arxiv_2304_04657.remark3LinearStep`,
  `Papers.arxiv_2304_04657.remark3AffineStep`.
- `Papers.arxiv_2304_04657.remark3_drive_properties`,
  `Papers.arxiv_2304_04657.remark3_linear_stronglyStable_and_integral_div`,
  `Papers.arxiv_2304_04657.remark3_linear_witness_ae_zero_and_integrable`,
  `Papers.arxiv_2304_04657.remark3_affine_stronglyStable_and_not_integrable_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.04657`), Section 2,
`Remark 3` (`\label{honig}`, lines 455–497).

## Formalization Notes

In `Remark 3` (`\label{honig}`, lines 481–496), for the purely linear recursion
$X_{n+1} = Z_{n+1} X_n$ with $\mathbb{E}[\log Z_0] = -2/3 < 0$, the stationary limit is
$V^* = 0$ a.s. (`remark3_linear_witness_ae_zero_and_integrable`), so $\mathbb{E}[V^*] = 0$
rather than $\infty$ (Fatou gives $0 \le \liminf \mathbb{E}[X_n(v)] = \infty$, not equality).
Adding unit drift $X_{n+1} = Z_{n+1} X_n + 1$ (`remark3AffineStep`) satisfies all hypotheses of
Proposition 1 and realizes $\mathbb{E}[|V^*|] = \infty$
(`remark3_affine_stronglyStable_and_not_integrable_witness`). See
`README.md#formalization-notes`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_04657

section Remark3Perpetuity

/-- Uniform probability measure on `Fin 3`, assigning mass `1 / 3` to each element. -/
noncomputable def remark3Marginal : Measure (Fin 3) :=
  Measure.sum fun j : Fin 3 ↦ (1 / 3 : ℝ≥0∞) • Measure.dirac j

/-- Definitional expansion of `remark3Marginal`. -/
lemma remark3Marginal_def :
    remark3Marginal = Measure.sum fun j : Fin 3 ↦ (1 / 3 : ℝ≥0∞) • Measure.dirac j := by rfl

/-- `remark3Marginal` is a probability measure on `Fin 3`. -/
instance instIsProbabilityMeasureRemark3Marginal : IsProbabilityMeasure remark3Marginal where
  measure_univ := by
    rw [remark3Marginal_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype,
      Fin.sum_univ_three]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one, one_div]
    rw [show (3 : ℝ≥0∞)⁻¹ + 3⁻¹ + 3⁻¹ = (3 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ by ring]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma remark3Marginal_singleton (j : Fin 3) : remark3Marginal {j} = 1 / 3 := by
  rw [remark3Marginal_def, Measure.sum_apply _ (MeasurableSet.singleton j), tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton j), smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [indicator_of_notMem (by simpa [mem_singleton_iff] using hij), mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Two-sided product probability measure $\bigotimes_{i \in \mathbb{Z}} \nu$ on `ℤ → Fin 3`. -/
noncomputable def remark3Prob : Measure (ℤ → Fin 3) :=
  Measure.infinitePi fun _ : ℤ ↦ remark3Marginal

/-- Definitional expansion of `remark3Prob`. -/
lemma remark3Prob_def :
    remark3Prob = Measure.infinitePi fun _ : ℤ ↦ remark3Marginal := by rfl

/-- `remark3Prob` is a probability measure on `ℤ → Fin 3`. -/
instance instIsProbabilityMeasureRemark3Prob : IsProbabilityMeasure remark3Prob := by
  rw [remark3Prob_def]; infer_instance

/-- Driving i.i.d. sequence $Z_i(\omega) \in \{e^{-2}, e^2\}$ with $\mathbb{P}(Z_0 = e^{-2}) = 2/3$
(`ω i ∈ {0, 1}`) and $\mathbb{P}(Z_0 = e^2) = 1/3$ (`ω i = 2`). -/
noncomputable def remark3Drive (i : ℤ) (ω : ℤ → Fin 3) : ℝ :=
  if (ω i).1 = 2 then Real.exp 2 else Real.exp (-2)

/-- Definitional expansion of `remark3Drive`. -/
lemma remark3Drive_def (i : ℤ) (ω : ℤ → Fin 3) :
    remark3Drive i ω = if (ω i).1 = 2 then Real.exp 2 else Real.exp (-2) := by rfl

/-- Linear multiplicative step $F(x, z) = z \cdot x$ on `EuclideanSpace ℝ (Fin 1)`. -/
def remark3LinearStep (x : EuclideanSpace ℝ (Fin 1)) (z : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  z • x

/-- Definitional expansion of `remark3LinearStep`. -/
lemma remark3LinearStep_def (x : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    remark3LinearStep x z = z • x := by rfl

/-- Affine perpetuity step $F(x, z) = z \cdot x + e_0$ on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def remark3AffineStep
    (x : EuclideanSpace ℝ (Fin 1)) (z : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  z • x + EuclideanSpace.single 0 1

/-- Definitional expansion of `remark3AffineStep`. -/
lemma remark3AffineStep_def (x : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    remark3AffineStep x z = z • x + EuclideanSpace.single 0 1 := by rfl

private lemma remark3_val_meas :
    Measurable (fun j : Fin 3 ↦ if j.1 = 2 then Real.exp 2 else Real.exp (-2)) :=
  measurable_of_countable _

private lemma remark3Drive_pos (i : ℤ) (ω : ℤ → Fin 3) : 0 < remark3Drive i ω := by
  rw [remark3Drive_def]; split_ifs <;> positivity

/-- Distributional and moment properties of `remark3Drive`: mutual independence, ergodicity,
$\mathbb{P}(Z_0 = e^{-2}) = 2/3$, $\mathbb{P}(Z_0 = e^2) = 1/3$,
$\mathbb{E}[\log Z_0] = -2/3 < 0$, and $\mathbb{E}[Z_1] = \frac{2}{3} e^{-2} + \frac{1}{3} e^2 >
1$. -/
theorem remark3_drive_properties :
    iIndepFun remark3Drive remark3Prob ∧
    (∀ i : ℤ, IdentDistrib (remark3Drive i) (remark3Drive 0) remark3Prob remark3Prob) ∧
    IsTwoSidedErgodicProcess remark3Drive remark3Prob ∧
    remark3Prob {ω | remark3Drive 0 ω = Real.exp (-2)} = 2 / 3 ∧
    remark3Prob {ω | remark3Drive 0 ω = Real.exp 2} = 1 / 3 ∧
    Integrable (fun ω ↦ Real.log (remark3Drive 0 ω)) remark3Prob ∧
    ∫ ω, Real.log (remark3Drive 0 ω) ∂remark3Prob = -2 / 3 ∧
    Integrable (remark3Drive 1) remark3Prob ∧
    ∫ ω, remark3Drive 1 ω ∂remark3Prob = 2 / 3 * Real.exp (-2) + 1 / 3 * Real.exp 2 ∧
    1 < ∫ ω, remark3Drive 1 ω ∂remark3Prob := by
  let ψ : Fin 3 → ℝ := fun j ↦ if j.1 = 2 then Real.exp 2 else Real.exp (-2)
  have hcoord_indep : iIndepFun (fun (i : ℤ) (ω : ℤ → Fin 3) ↦ ω i) remark3Prob := by
    rw [remark3Prob_def]
    exact iIndepFun_infinitePi (P := fun _ : ℤ ↦ remark3Marginal) (X := fun _ ↦ id)
      fun _ ↦ measurable_id
  have hcoord_map : ∀ i : ℤ, remark3Prob.map (fun ω : ℤ → Fin 3 ↦ ω i) = remark3Marginal :=
    fun i ↦ by rw [remark3Prob_def]; exact Measure.infinitePi_map_eval _ i
  have hZ_meas : ∀ i : ℤ, Measurable (remark3Drive i) := fun i ↦ by
    have heq : remark3Drive i = ψ ∘ fun ω : ℤ → Fin 3 ↦ ω i :=
      funext fun ω ↦ remark3Drive_def i ω
    rw [heq]; exact remark3_val_meas.comp (measurable_pi_apply i)
  have hZ_indep : iIndepFun remark3Drive remark3Prob := by
    have heq : remark3Drive = fun i ω ↦ ψ (ω i) :=
      funext fun i ↦ funext fun ω ↦ remark3Drive_def i ω
    rw [heq]; exact hcoord_indep.comp (fun _ ↦ ψ) fun _ ↦ remark3_val_meas
  have hZ_ident : ∀ i : ℤ, IdentDistrib (remark3Drive i) (remark3Drive 0)
      remark3Prob remark3Prob := fun i ↦
    { aemeasurable_fst := (hZ_meas i).aemeasurable
      aemeasurable_snd := (hZ_meas 0).aemeasurable
      map_eq := by
        have hc : ∀ j : ℤ, remark3Prob.map (remark3Drive j) = remark3Marginal.map ψ := fun j ↦ by
          have hj : remark3Drive j = ψ ∘ fun ω : ℤ → Fin 3 ↦ ω j :=
            funext fun ω ↦ remark3Drive_def j ω
          rw [hj, ← Measure.map_map remark3_val_meas (measurable_pi_apply j), hcoord_map j]
        rw [hc i, hc 0] }
  have hZ_erg : IsTwoSidedErgodicProcess remark3Drive remark3Prob :=
    isTwoSidedErgodicProcess_of_iIndepFun_identDistrib hZ_indep hZ_ident
  have hexp_ne : Real.exp 2 ≠ Real.exp (-2) := fun h ↦ by
    have := Real.exp_injective h; norm_num at this
  have hm_real : ∀ j : Fin 3, remark3Marginal.real {j} = 1 / 3 := fun j ↦ by
    rw [measureReal_def, remark3Marginal_singleton j]; norm_num
  have hp_neg2 : remark3Prob {ω | remark3Drive 0 ω = Real.exp (-2)} = 2 / 3 := by
    have hpre : {ω : ℤ → Fin 3 | remark3Drive 0 ω = Real.exp (-2)} =
        (fun ω : ℤ → Fin 3 ↦ ω 0) ⁻¹' ({0, 1} : Set (Fin 3)) := by
      ext ω; simp only [mem_ofPred, mem_preimage, mem_insert_iff, mem_singleton_iff,
        remark3Drive_def]
      match ω 0 with
      | ⟨0, _⟩ | ⟨1, _⟩ => simp
      | ⟨2, _⟩ => simp [hexp_ne]
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete, hcoord_map 0,
      Set.insert_eq, measure_union (by simp) (MeasurableSet.singleton 1),
      remark3Marginal_singleton 0, remark3Marginal_singleton 1,
      div_eq_mul_inv, one_mul, div_eq_mul_inv]
    ring
  have hp_pos2 : remark3Prob {ω | remark3Drive 0 ω = Real.exp 2} = 1 / 3 := by
    have hpre : {ω : ℤ → Fin 3 | remark3Drive 0 ω = Real.exp 2} =
        (fun ω : ℤ → Fin 3 ↦ ω 0) ⁻¹' ({2} : Set (Fin 3)) := by
      ext ω; simp only [mem_ofPred, mem_preimage, mem_singleton_iff, remark3Drive_def]
      match ω 0 with
      | ⟨0, _⟩ | ⟨1, _⟩ => simp [hexp_ne.symm]
      | ⟨2, _⟩ => simp
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete, hcoord_map 0,
      remark3Marginal_singleton 2]
  have hlog_int : Integrable (fun ω ↦ Real.log (remark3Drive 0 ω)) remark3Prob := by
    refine Integrable.of_bound (Real.measurable_log.comp (hZ_meas 0)).aestronglyMeasurable 2
      (Eventually.of_forall fun ω ↦ ?_)
    rw [remark3Drive_def]; split_ifs <;> simp [Real.log_exp]
  have hψ0 : ψ 0 = Real.exp (-2) := rfl
  have hψ1 : ψ 1 = Real.exp (-2) := rfl
  have hψ2 : ψ 2 = Real.exp 2 := rfl
  have hlog_val : ∫ ω, Real.log (remark3Drive 0 ω) ∂remark3Prob = -2 / 3 := by
    have heq : ∫ ω, Real.log (remark3Drive 0 ω) ∂remark3Prob =
        ∫ j, Real.log (ψ j) ∂(remark3Prob.map (fun ω : ℤ → Fin 3 ↦ ω 0)) := by
      have h1 : (fun ω ↦ Real.log (remark3Drive 0 ω)) = fun ω ↦ Real.log (ψ (ω 0)) :=
        funext fun ω ↦ by simp [ψ, remark3Drive_def]
      rw [h1]
      exact (integral_map (μ := remark3Prob) (φ := fun ω : ℤ → Fin 3 ↦ ω 0)
        (f := fun j : Fin 3 ↦ Real.log (ψ j)) (measurable_pi_apply 0).aemeasurable
        (Real.measurable_log.comp remark3_val_meas).aestronglyMeasurable).symm
    rw [heq, hcoord_map 0, integral_fintype Integrable.of_finite, Fin.sum_univ_three,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hm_real 0, hm_real 1, hm_real 2,
      hψ0, hψ1, hψ2, Real.log_exp, Real.log_exp]
    ring
  have hZ1_int : Integrable (remark3Drive 1) remark3Prob := by
    refine Integrable.of_bound (hZ_meas 1).aestronglyMeasurable (Real.exp 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (remark3Drive_pos 1 ω).le, remark3Drive_def]
    split_ifs
    · exact le_rfl
    · exact Real.exp_le_exp.mpr (by norm_num)
  have hZ1_val : ∫ ω, remark3Drive 1 ω ∂remark3Prob =
      2 / 3 * Real.exp (-2) + 1 / 3 * Real.exp 2 := by
    have heq : ∫ ω, remark3Drive 1 ω ∂remark3Prob =
        ∫ j, ψ j ∂(remark3Prob.map (fun ω : ℤ → Fin 3 ↦ ω 1)) := by
      have h1 : remark3Drive 1 = fun ω ↦ ψ (ω 1) := funext fun ω ↦ remark3Drive_def 1 ω
      rw [h1]
      exact (integral_map (μ := remark3Prob) (φ := fun ω : ℤ → Fin 3 ↦ ω 1)
        (f := ψ) (measurable_pi_apply 1).aemeasurable
        remark3_val_meas.aestronglyMeasurable).symm
    rw [heq, hcoord_map 1, integral_fintype Integrable.of_finite, Fin.sum_univ_three,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hm_real 0, hm_real 1, hm_real 2, hψ0, hψ1, hψ2]
    ring
  have hZ1_gt_one : 1 < ∫ ω, remark3Drive 1 ω ∂remark3Prob := by
    rw [hZ1_val]
    have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hexpm2 : (0 : ℝ) < Real.exp (-2) := Real.exp_pos (-2)
    linarith
  exact ⟨hZ_indep, hZ_ident, hZ_erg, hp_neg2, hp_pos2, hlog_int, hlog_val, hZ1_int, hZ1_val,
    hZ1_gt_one⟩

private lemma integral_prod_remark3Drive (n : ℕ) :
    Integrable (fun ω ↦ ∏ j ∈ Finset.range n, remark3Drive ((j : ℤ) + 1) ω) remark3Prob ∧
    ∫ ω, (∏ j ∈ Finset.range n, remark3Drive ((j : ℤ) + 1) ω) ∂remark3Prob =
      (2 / 3 * Real.exp (-2) + 1 / 3 * Real.exp 2) ^ n := by
  obtain ⟨hZ_indep, hZ_ident, _, _, _, _, _, hZ1_int, hZ1_val, _⟩ := remark3_drive_properties
  let U : ℕ → (ℤ → Fin 3) → ℝ := fun j ω ↦ remark3Drive ((j : ℤ) + 1) ω
  have hinj : Function.Injective (fun j : ℕ ↦ ((j : ℤ) + 1)) := fun _ _ h ↦ by dsimp at h; omega
  have hU_indep : iIndepFun U remark3Prob := hZ_indep.precomp hinj
  have hU_meas : ∀ j : ℕ, Measurable (U j) := fun j ↦ by
    have heq : U j = (fun i : Fin 3 ↦ if i.1 = 2 then Real.exp 2 else Real.exp (-2)) ∘
        fun ω : ℤ → Fin 3 ↦ ω ((j : ℤ) + 1) :=
      funext fun ω ↦ remark3Drive_def _ ω
    rw [heq]; exact remark3_val_meas.comp (measurable_pi_apply _)
  have hU_int : ∀ j : ℕ, Integrable (U j) remark3Prob := fun j ↦
    ((hZ_ident ((j : ℤ) + 1)).trans (hZ_ident 1).symm).integrable_iff.mpr hZ1_int
  have hU_exp : ∀ j : ℕ, ∫ ω, U j ω ∂remark3Prob =
      2 / 3 * Real.exp (-2) + 1 / 3 * Real.exp 2 := fun j ↦
    (((hZ_ident ((j : ℤ) + 1)).trans (hZ_ident 1).symm).integral_eq).trans hZ1_val
  suffices hU_prod : ∀ m : ℕ, Integrable (∏ j ∈ Finset.range m, U j) remark3Prob ∧
      ∫ ω, (∏ j ∈ Finset.range m, U j) ω ∂remark3Prob =
        (2 / 3 * Real.exp (-2) + 1 / 3 * Real.exp 2) ^ m by
    refine ⟨(hU_prod n).1.congr (Eventually.of_forall fun ω ↦ by simp [U]), ?_⟩
    simpa only [Finset.prod_apply, U] using (hU_prod n).2
  intro m; induction m with
  | zero =>
    rw [Finset.prod_range_zero]
    exact ⟨integrable_const (1 : ℝ), by simp⟩
  | succ m ih =>
    rcases ih with ⟨hint_m, hexp_m⟩
    have hind : (∏ j ∈ Finset.range m, U j) ⟂ᵢ[remark3Prob] U m :=
      hU_indep.indepFun_prod_range_succ hU_meas m
    rw [Finset.prod_range_succ]
    refine ⟨hind.integrable_mul hint_m (hU_int m), ?_⟩
    have hmul := hind.integral_mul_eq_mul_integral hint_m.aestronglyMeasurable
      (hU_int m).aestronglyMeasurable
    exact hmul.trans (by rw [hexp_m, hU_exp m, pow_succ])

private lemma log_abs_remark3Drive_one :
    Integrable (fun ω ↦ Real.log |remark3Drive 1 ω|) remark3Prob ∧
    ∫ ω, Real.log |remark3Drive 1 ω| ∂remark3Prob < 0 := by
  obtain ⟨_, hZ_ident, _, _, _, hlog0_int, hlog0_val, _, _, _⟩ := remark3_drive_properties
  have hlog1_id := (hZ_ident 1).comp (Real.measurable_log.comp continuous_abs.measurable)
  have hlog0_eq : ((Real.log ∘ abs) ∘ remark3Drive 0) = fun ω ↦ Real.log (remark3Drive 0 ω) :=
    funext fun ω ↦ by simp [abs_of_pos (remark3Drive_pos 0 ω)]
  have hlog1_eq : ((Real.log ∘ abs) ∘ remark3Drive 1) = fun ω ↦ Real.log |remark3Drive 1 ω| := rfl
  have hint : Integrable (fun ω ↦ Real.log |remark3Drive 1 ω|) remark3Prob := by
    rw [← hlog1_eq]; exact hlog1_id.integrable_iff.mpr (hlog0_eq.symm ▸ hlog0_int)
  refine ⟨hint, ?_⟩
  change ∫ ω, ((Real.log ∘ abs) ∘ remark3Drive 1) ω ∂remark3Prob < 0
  rw [hlog1_id.integral_eq, hlog0_eq, hlog0_val]
  norm_num

/-- Valid conclusions for the linear iteration $X_{n+1} = Z_{n+1} X_n$ driven by `remark3Drive`:
strong stability holds via `isStronglyStable_of_oneStepContraction_log_lt_zero`, while for every
initial vector `v` with `0 < v 0`, $\mathbb{E}[X_n(v)_0] = (\frac{2}{3} e^{-2} + \frac{1}{3}
e^2)^n v_0 \to +\infty$. -/
theorem remark3_linear_stronglyStable_and_integral_div :
    IsStronglyStable remark3LinearStep remark3Drive remark3Prob ∧
    (∀ (v : EuclideanSpace ℝ (Fin 1)) (n : ℕ),
      ∫ ω, (forwardIter remark3LinearStep remark3Drive v n ω) 0 ∂remark3Prob =
        (2 / 3 * Real.exp (-2) + 1 / 3 * Real.exp 2) ^ n * v 0) ∧
    (∀ v : EuclideanSpace ℝ (Fin 1), 0 < v 0 →
      Tendsto (fun n : ℕ ↦
        ∫ ω, (forwardIter remark3LinearStep remark3Drive v n ω) 0 ∂remark3Prob)
        atTop atTop) := by
  obtain ⟨_, _, hZ_erg, _, _, _, _, _, hZ1_val, hZ1_gt⟩ := remark3_drive_properties
  obtain ⟨hlog1_int, hlog1_neg⟩ := log_abs_remark3Drive_one
  have hF_meas : Measurable (Function.uncurry remark3LinearStep) := by
    have heq : Function.uncurry remark3LinearStep =
        fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.2 • p.1 := funext fun ⟨x, z⟩ ↦ rfl
    rw [heq]; exact measurable_snd.smul measurable_fst
  have hF0 : Integrable (fun ω ↦ ‖remark3LinearStep 0 (remark3Drive 1 ω)‖) remark3Prob := by
    simp [remark3LinearStep_def]
  have hStable : IsStronglyStable remark3LinearStep remark3Drive remark3Prob :=
    isStronglyStable_of_oneStepContraction_log_lt_zero hZ_erg hF_meas hF0
      continuous_abs.measurable abs_nonneg
      (fun x x' z ↦ by
        rw [remark3LinearStep_def, remark3LinearStep_def, ← smul_sub, norm_smul, Real.norm_eq_abs])
      (Eventually.of_forall fun ω ↦ abs_pos.mpr (remark3Drive_pos 1 ω).ne')
      hlog1_int hlog1_neg
  have hcoord : ∀ (v : EuclideanSpace ℝ (Fin 1)) (n : ℕ) (ω : ℤ → Fin 3),
      (forwardIter remark3LinearStep remark3Drive v n ω) 0 =
        (∏ j ∈ Finset.range n, remark3Drive ((j : ℤ) + 1) ω) * v 0 := fun v n ω ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [forwardIter_succ, remark3LinearStep_def, PiLp.smul_apply, smul_eq_mul, ih,
        Finset.prod_range_succ]
      ring
  have hint_eq : ∀ (v : EuclideanSpace ℝ (Fin 1)) (n : ℕ),
      ∫ ω, (forwardIter remark3LinearStep remark3Drive v n ω) 0 ∂remark3Prob =
        (2 / 3 * Real.exp (-2) + 1 / 3 * Real.exp 2) ^ n * v 0 := fun v n ↦ by
    simp_rw [hcoord v n, integral_mul_const, (integral_prod_remark3Drive n).2]
  refine ⟨hStable, hint_eq, fun v hv ↦ ?_⟩
  simp_rw [hint_eq v]
  have hc_gt : 1 < 2 / 3 * Real.exp (-2) + 1 / 3 * Real.exp 2 := by rwa [← hZ1_val]
  exact (tendsto_pow_atTop_atTop_of_one_lt hc_gt).atTop_mul_const hv

/-- Counterexample to the literal conclusion $\mathbb{E}[V^*] = \infty$ for the purely linear
recursion $X_{n+1} = Z_{n+1} X_n$: every strong-stability witness `VStar` satisfies
`VStar =ᵐ[remark3Prob] 0` and `Integrable VStar remark3Prob` with `∫ ‖VStar ω‖ = 0`. -/
theorem remark3_linear_witness_ae_zero_and_integrable
    {VStar : (ℤ → Fin 3) → EuclideanSpace ℝ (Fin 1)}
    (hErg : IsErgodicProcess (forwardIterRand remark3LinearStep remark3Drive VStar) remark3Prob) :
    VStar =ᵐ[remark3Prob] 0 ∧ Integrable VStar remark3Prob ∧
    ∫ ω, ‖VStar ω‖ ∂remark3Prob = 0 := by
  have hErg0 : IsErgodicProcess
      (forwardIterRand remark3LinearStep remark3Drive (fun _ ↦ 0)) remark3Prob := by
    have h0_eq : forwardIterRand remark3LinearStep remark3Drive (fun _ ↦ 0) =
        twoSidedSlidingFactor (fun _ : ℤ → ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) remark3Drive ∘
          Nat.cast := by
      ext n ω i
      have hit : ∀ m : ℕ, forwardIter remark3LinearStep remark3Drive 0 m ω = 0 := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [forwardIter_succ, ih, remark3LinearStep_def, smul_zero]
      simp [forwardIterRand_def, hit n]
    rw [h0_eq]
    exact (remark3_drive_properties.2.2.1.twoSidedSlidingFactor measurable_const).toOneSided_zero
  obtain ⟨hStable, _, _⟩ := remark3_linear_stronglyStable_and_integral_div
  obtain ⟨W, hErgW, hConvW⟩ := isStronglyStable_iff.mp hStable
  have hid1 := identDistrib_of_isStronglyStable_witnesses hErg hErgW hConvW
  have hid0 := identDistrib_of_isStronglyStable_witnesses hErg0 hErgW hConvW
  have hid : IdentDistrib VStar (fun _ ↦ 0) remark3Prob remark3Prob := hid1.trans hid0.symm
  have hae : VStar =ᵐ[remark3Prob] 0 := by
    have hm : MeasurableSet ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) :=
      (MeasurableSet.singleton 0).compl
    have h0 : remark3Prob {ω | VStar ω ≠ 0} = 0 := by
      change remark3Prob (VStar ⁻¹' {0}ᶜ) = 0
      rw [hid.measure_mem_eq hm]; simp
    exact ae_iff.mpr h0
  have hInt : Integrable VStar remark3Prob := (integrable_zero _ _ _).congr hae.symm
  have hnorm0 : (fun ω ↦ ‖VStar ω‖) =ᵐ[remark3Prob] fun _ ↦ (0 : ℝ) :=
    hae.mono fun _ h ↦ by dsimp at h ⊢; rw [h, norm_zero]
  exact ⟨hae, hInt, (integral_congr_ae hnorm0).trans (integral_zero _ _)⟩

/-- Sharp affine perpetuity repair $X_{n+1} = Z_{n+1} X_n + e_0$: all hypotheses of
`isStronglyStable_of_oneStepContraction_log_lt_zero` hold (hence `IsStronglyStable`), and every
stationary/ergodic solution witness `VStar` satisfies `¬ Integrable VStar remark3Prob` (so
$\int^- \|V^*\|_e\,d\mu = \infty$). -/
theorem remark3_affine_stronglyStable_and_not_integrable_witness :
    IsStronglyStable remark3AffineStep remark3Drive remark3Prob ∧
    (∀ VStar : (ℤ → Fin 3) → EuclideanSpace ℝ (Fin 1),
      IsErgodicProcess (forwardIterRand remark3AffineStep remark3Drive VStar) remark3Prob →
        ¬ Integrable VStar remark3Prob ∧ ∫⁻ ω, ‖VStar ω‖ₑ ∂remark3Prob = ⊤) := by
  obtain ⟨hZ_indep, hZ_ident, hZ_erg, _, _, _, _, _, hZ1_val, hZ1_gt⟩ := remark3_drive_properties
  obtain ⟨hlog1_int, hlog1_neg⟩ := log_abs_remark3Drive_one
  have hF_meas : Measurable (Function.uncurry remark3AffineStep) := by
    have heq : Function.uncurry remark3AffineStep =
        fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.2 • p.1 + EuclideanSpace.single 0 1 :=
      funext fun ⟨x, z⟩ ↦ rfl
    rw [heq]; exact (measurable_snd.smul measurable_fst).add measurable_const
  have hF0 : Integrable (fun ω ↦ ‖remark3AffineStep 0 (remark3Drive 1 ω)‖) remark3Prob := by
    have heq : (fun ω : ℤ → Fin 3 ↦ ‖remark3AffineStep 0 (remark3Drive 1 ω)‖) =
        fun _ ↦ ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ :=
      funext fun _ ↦ by simp [remark3AffineStep_def]
    rw [heq]; exact integrable_const _
  have hF_lip : ∀ x x' : EuclideanSpace ℝ (Fin 1), ∀ z : ℝ,
      ‖remark3AffineStep x z - remark3AffineStep x' z‖ ≤ |z| * ‖x - x'‖ := fun x x' z ↦ by
    rw [remark3AffineStep_def, remark3AffineStep_def, add_sub_add_right_eq_sub, ← smul_sub,
      norm_smul, Real.norm_eq_abs]
  have hStable : IsStronglyStable remark3AffineStep remark3Drive remark3Prob :=
    isStronglyStable_of_oneStepContraction_log_lt_zero hZ_erg hF_meas hF0
      continuous_abs.measurable abs_nonneg hF_lip
      (Eventually.of_forall fun ω ↦ abs_pos.mpr (remark3Drive_pos 1 ω).ne')
      hlog1_int hlog1_neg
  refine ⟨hStable, fun VStar hErgV ↦ ?_⟩
  have hnot_int : ¬ Integrable VStar remark3Prob := fun hIntV ↦ by
    obtain ⟨W, hErgW, hConvW⟩ := isStronglyStable_iff.mp hStable
    have hV_ae : AEMeasurable VStar remark3Prob := by simpa using hErgV.aemeasurable 0
    let V₀ : (ℤ → Fin 3) → EuclideanSpace ℝ (Fin 1) := hV_ae.mk VStar
    have hV₀_meas : Measurable V₀ := hV_ae.measurable_mk
    have hVV₀ : VStar =ᵐ[remark3Prob] V₀ := hV_ae.ae_eq_mk
    have hIntV₀ : Integrable V₀ remark3Prob := hIntV.congr hVV₀
    have hStatV₀ : IsStationaryProcess
        (forwardIterRand remark3AffineStep remark3Drive V₀) remark3Prob :=
      hErgV.isStationaryProcess.congr_ae fun n ↦
        hVV₀.mono fun _ h ↦ by simp [forwardIterRand_def, h]
    have hConv0 : ∀ᵐ ω ∂remark3Prob, Tendsto (fun n : ℕ ↦
        dist (forwardIter remark3AffineStep remark3Drive 0 n ω)
          (forwardIterRand remark3AffineStep remark3Drive V₀ n ω)) atTop (𝓝 0) := by
      filter_upwards [hConvW (fun _ ↦ 0) measurable_const, hConvW V₀ hV₀_meas] with ω h0 h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using h0.add h1) (fun _ ↦ dist_nonneg) fun n ↦ ?_
      simpa only [forwardIterRand_def, dist_comm _ (forwardIter _ _ (W ω) n ω)] using
        dist_triangle (forwardIter remark3AffineStep remark3Drive 0 n ω)
          (forwardIter remark3AffineStep remark3Drive (W ω) n ω)
          (forwardIter remark3AffineStep remark3Drive (V₀ ω) n ω)
    have hZ_meas : ∀ i : ℤ, Measurable (remark3Drive i) := fun i ↦ by
      have heq : remark3Drive i =
          (fun j : Fin 3 ↦ if j.1 = 2 then Real.exp 2 else Real.exp (-2)) ∘
            fun ω : ℤ → Fin 3 ↦ ω i :=
        funext fun ω ↦ remark3Drive_def i ω
      rw [heq]; exact remark3_val_meas.comp (measurable_pi_apply i)
    have hfwd_nn : ∀ (n : ℕ) (ω : ℤ → Fin 3),
        0 ≤ (forwardIter remark3AffineStep remark3Drive 0 n ω) 0 := fun n ω ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [forwardIter_succ, remark3AffineStep_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_eq_same]
        have hp := remark3Drive_pos ((n : ℤ) + 1) ω
        nlinarith
    let π₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    have hπ₀_meas : Measurable π₀ := (PiLp.continuous_apply 2 _ 0).measurable
    have hV₀_nn : ∀ᵐ ω ∂remark3Prob, 0 ≤ π₀ (V₀ ω) := by
      have hk_zero : ∀ k : ℕ, remark3Prob {ω | π₀ (V₀ ω) ≤ -(1 / ((k : ℝ) + 1))} = 0 := fun k ↦ by
        let ε : ℝ := 1 / ((k : ℝ) + 1)
        have hε : 0 < ε := by positivity
        let B : ℕ → Set (ℤ → Fin 3) := fun n ↦
          {ω | ε ≤ dist (forwardIter remark3AffineStep remark3Drive 0 n ω)
            (forwardIterRand remark3AffineStep remark3Drive V₀ n ω)}
        have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦ measurableSet_le measurable_const
          ((measurable_forwardIter hF_meas hZ_meas 0 n).dist
            (measurable_forwardIterRand hF_meas hZ_meas hV₀_meas n))
        have hB_tend : Tendsto (fun n : ℕ ↦ remark3Prob (B n)) atTop (𝓝 0) := by
          have h1 := tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
            (fun n ↦ measurable_one.indicator (hB_meas n))
            (fun n ↦ Eventually.of_forall fun x ↦ by by_cases hx : x ∈ B n <;> simp [hx])
            (by simp)
            (hConv0.mono fun x hx ↦ (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr'
              ((hx.eventually (gt_mem_nhds hε)).mono fun n hn ↦
                (indicator_of_notMem (not_le_of_gt hn) _).symm))
          simpa only [lintegral_indicator_one (hB_meas _), lintegral_zero] using h1
        have hle_n : ∀ n : ℕ, remark3Prob {ω | π₀ (V₀ ω) ≤ -ε} ≤ remark3Prob (B n) := fun n ↦ by
          have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | π₀ x ≤ -ε} :=
            measurableSet_le hπ₀_meas measurable_const
          have hid_n := ((hStatV₀.identDistrib_coord n).measure_mem_eq hm).symm
          have hY : remark3Prob {ω | π₀ (V₀ ω) ≤ -ε} =
              remark3Prob {ω | π₀ (forwardIterRand remark3AffineStep remark3Drive V₀ n ω) ≤ -ε} :=
            by simpa only [Set.preimage, mem_ofPred, forwardIterRand_zero] using hid_n
          rw [hY]
          refine measure_mono fun ω hω ↦ ?_
          change π₀ (forwardIterRand remark3AffineStep remark3Drive V₀ n ω) ≤ -ε at hω
          change ε ≤ _
          have h0_nn := hfwd_nn n ω
          have hcoord_le : |(forwardIter remark3AffineStep remark3Drive 0 n ω) 0 -
              (forwardIterRand remark3AffineStep remark3Drive V₀ n ω) 0| ≤
              dist (forwardIter remark3AffineStep remark3Drive 0 n ω)
                (forwardIterRand remark3AffineStep remark3Drive V₀ n ω) := by
            rw [dist_eq_norm]
            simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
              PiLp.norm_apply_le (forwardIter remark3AffineStep remark3Drive 0 n ω -
                forwardIterRand remark3AffineStep remark3Drive V₀ n ω) 0
          have habs := le_abs_self ((forwardIter remark3AffineStep remark3Drive 0 n ω) 0 -
            (forwardIterRand remark3AffineStep remark3Drive V₀ n ω) 0)
          dsimp [π₀] at hω
          linarith
        exact nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hB_tend hle_n)
      have hneg_sub : {ω : ℤ → Fin 3 | ¬ 0 ≤ π₀ (V₀ ω)} ⊆
          ⋃ k : ℕ, {ω | π₀ (V₀ ω) ≤ -(1 / ((k : ℝ) + 1))} := fun ω hω ↦ by
        change ¬ 0 ≤ π₀ (V₀ ω) at hω
        rw [not_le] at hω
        obtain ⟨k, hk⟩ := exists_nat_gt ((-π₀ (V₀ ω))⁻¹)
        refine mem_iUnion.mpr ⟨k, ?_⟩
        have hpos : 0 < -π₀ (V₀ ω) := neg_pos.mpr hω
        have hk1 : 1 / (-π₀ (V₀ ω)) < (k : ℝ) + 1 := by
          rw [one_div]; exact hk.trans (by linarith)
        have hdiv : 1 / ((k : ℝ) + 1) < -π₀ (V₀ ω) :=
          (one_div_lt (by positivity) hpos).mpr hk1
        change π₀ (V₀ ω) ≤ -(1 / ((k : ℝ) + 1))
        linarith
      refine ae_iff.mpr (nonpos_iff_eq_zero.mp ((measure_mono hneg_sub).trans ?_))
      refine (measure_iUnion_le _).trans ?_
      simp_rw [hk_zero, tsum_zero]
      exact le_rfl
    have hbwd_coord : ∀ (n : ℕ) (ω : ℤ → Fin 3),
        (backwardIter remark3AffineStep remark3Drive 0 n ω) 0 =
          ∑ k ∈ Finset.range n, ∏ j ∈ Finset.range k, remark3Drive ((j : ℤ) + 1) ω :=
      fun n ω ↦ by
        have hb : ∀ (x : EuclideanSpace ℝ (Fin 1)) (m : ℕ),
            (backwardIter remark3AffineStep remark3Drive x m ω) 0 =
              (∏ j ∈ Finset.range m, remark3Drive ((j : ℤ) + 1) ω) * x 0 +
                ∑ k ∈ Finset.range m, ∏ j ∈ Finset.range k, remark3Drive ((j : ℤ) + 1) ω := by
          intro x m; induction m generalizing x with
          | zero => simp
          | succ m ih =>
            rw [backwardIter_succ, ih, remark3AffineStep_def, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, PiLp.single_eq_same, Finset.sum_range_succ, Finset.prod_range_succ]
            ring
        simpa using hb 0 n
    have hbwd_sum : ∀ m : ℕ,
        Integrable (fun ω ↦ ∑ k ∈ Finset.range m,
          ∏ j ∈ Finset.range k, remark3Drive ((j : ℤ) + 1) ω) remark3Prob ∧
        (m : ℝ) ≤ ∫ ω, (∑ k ∈ Finset.range m,
          ∏ j ∈ Finset.range k, remark3Drive ((j : ℤ) + 1) ω) ∂remark3Prob := by
      intro m; induction m with
      | zero => exact ⟨integrable_zero _ _ _, by simp⟩
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        refine ⟨ih.1.add (integral_prod_remark3Drive m).1, ?_⟩
        rw [integral_add ih.1 (integral_prod_remark3Drive m).1, (integral_prod_remark3Drive m).2]
        have hc1 : (1 : ℝ) ≤ 2 / 3 * Real.exp (-2) + 1 / 3 * Real.exp 2 := by
          linarith [hZ1_val, hZ1_gt]
        have hp1 : (1 : ℝ) ≤ (2 / 3 * Real.exp (-2) + 1 / 3 * Real.exp 2) ^ m := one_le_pow₀ hc1
        push_cast; linarith [ih.2]
    have hIntV₀_coord : Integrable (fun ω ↦ π₀ (V₀ ω)) remark3Prob :=
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).integrable_comp hIntV₀)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (∫ ω, π₀ (V₀ ω) ∂remark3Prob)
    have hfb_id := (identDistrib_forwardIter_backwardIter hF_meas hZ_indep hZ_ident
      (0 : EuclideanSpace ℝ (Fin 1)) N).comp hπ₀_meas
    have hbwd_int : Integrable
        (fun ω ↦ π₀ (backwardIter remark3AffineStep remark3Drive 0 N ω)) remark3Prob := by
      have heq : (fun ω ↦ π₀ (backwardIter remark3AffineStep remark3Drive 0 N ω)) =
          fun ω ↦ ∑ k ∈ Finset.range N, ∏ j ∈ Finset.range k, remark3Drive ((j : ℤ) + 1) ω :=
        funext fun ω ↦ hbwd_coord N ω
      exact heq ▸ (hbwd_sum N).1
    have hfwd_int : Integrable
        (fun ω ↦ π₀ (forwardIter remark3AffineStep remark3Drive 0 N ω)) remark3Prob :=
      hfb_id.integrable_iff.mpr hbwd_int
    have hN_le_fwd : (N : ℝ) ≤
        ∫ ω, π₀ (forwardIter remark3AffineStep remark3Drive 0 N ω) ∂remark3Prob := by
      change (N : ℝ) ≤ ∫ ω, (π₀ ∘ forwardIter remark3AffineStep remark3Drive 0 N) ω ∂remark3Prob
      rw [hfb_id.integral_eq]
      have heq : (π₀ ∘ backwardIter remark3AffineStep remark3Drive 0 N) =
          fun ω ↦ ∑ k ∈ Finset.range N, ∏ j ∈ Finset.range k, remark3Drive ((j : ℤ) + 1) ω :=
        funext fun ω ↦ hbwd_coord N ω
      rw [heq]; exact (hbwd_sum N).2
    have hmono_ae : (fun ω ↦ π₀ (forwardIter remark3AffineStep remark3Drive 0 N ω)) ≤ᵐ[remark3Prob]
        fun ω ↦ π₀ (forwardIterRand remark3AffineStep remark3Drive V₀ N ω) := by
      filter_upwards [hV₀_nn] with ω hω
      rw [forwardIterRand_def]
      dsimp only [π₀] at hω ⊢
      have hstep : ∀ m : ℕ,
          (forwardIter remark3AffineStep remark3Drive 0 m ω) 0 ≤
            (forwardIter remark3AffineStep remark3Drive (V₀ ω) m ω) 0 := fun m ↦ by
        induction m with
        | zero => simpa using hω
        | succ m ih =>
          rw [forwardIter_succ, forwardIter_succ, remark3AffineStep_def, remark3AffineStep_def,
            PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
            smul_eq_mul]
          exact add_le_add_left (mul_le_mul_of_nonneg_left ih (remark3Drive_pos _ ω).le) _
      exact hstep N
    have hstat_id := (hStatV₀.identDistrib_coord N).comp hπ₀_meas
    have hrand_int : Integrable
        (fun ω ↦ π₀ (forwardIterRand remark3AffineStep remark3Drive V₀ N ω)) remark3Prob := by
      have h0 : Integrable (π₀ ∘ forwardIterRand remark3AffineStep remark3Drive V₀ 0)
          remark3Prob := by
        simpa only [forwardIterRand_zero] using (show Integrable (π₀ ∘ V₀) remark3Prob from
          hIntV₀_coord)
      exact hstat_id.integrable_iff.mpr h0
    have hle_V₀ : ∫ ω, π₀ (forwardIter remark3AffineStep remark3Drive 0 N ω) ∂remark3Prob ≤
        ∫ ω, π₀ (V₀ ω) ∂remark3Prob := by
      refine (integral_mono_ae hfwd_int hrand_int hmono_ae).trans_eq ?_
      simpa [Function.comp_def, forwardIterRand_zero] using hstat_id.integral_eq
    linarith
  refine ⟨hnot_int, ?_⟩
  by_contra hlt
  have hV_ae : AEMeasurable VStar remark3Prob := by simpa using hErgV.aemeasurable 0
  exact hnot_int ⟨hV_ae.aestronglyMeasurable, Ne.lt_top hlt⟩

end Remark3Perpetuity

end Papers.arxiv_2304_04657
