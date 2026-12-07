module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014v3,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2309_02014.MinibatchSampling

import PaperLib.Probability.Concentration.MatrixBernstein.VectorDilation
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Dimension-Free Vector Bernstein Concentration for PROMISE

Formalizes the dimension-free vector Bernstein concentration inequalities and high-probability
quantile inversions used in the local convergence analysis of SketchySVRG (`arXiv:2309.02014v3`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Independent Euclidean vector Bernstein inequalities**: sharp `4 * exp` and `8 * exp`
   sample-mean exponential tail bounds (`vector_bernstein_avg_indep_four`,
   `vector_bernstein_avg_indep`) and `1 - δ` quantile inversion
   (`vector_bernstein_avg_quantile_indep`).
2. **Without-replacement vector Bernstein inequalities**: sharp `4 * exp` and `8 * exp`
   sample-mean tail bounds (`vector_bernstein_avg_withoutReplacement_four`,
   `vector_bernstein_avg_withoutReplacement`) and `1 - δ` quantile inversion
   (`vector_bernstein_avg_quantile_withoutReplacement`) on any real inner product space `E`.
3. **`H⁻¹`-weighted without-replacement deviation bound**:
   `weightedNorm_inv_bernstein_withoutReplacement` for `miniBatchAvg v (permBatch e (π ω))` in
   `Matrix.weightedNorm H⁻¹`.
4. **Concrete `Fin 2` non-vacuity witness**: `exists_vector_bernstein_witness_fin_two` jointly
   verifies `vector_bernstein_avg_quantile_indep` on `Fin 2 → Fin 2` and
   `weightedNorm_inv_bernstein_withoutReplacement` on anisotropic `H = Matrix.diagonal ![2, 8]`.

## Main declarations

* `Papers.arxiv_2309_02014.vector_bernstein_avg_indep_four`,
  `Papers.arxiv_2309_02014.vector_bernstein_avg_indep`,
  `Papers.arxiv_2309_02014.vector_bernstein_avg_quantile_indep`
* `Papers.arxiv_2309_02014.vector_bernstein_avg_withoutReplacement_four`,
  `Papers.arxiv_2309_02014.vector_bernstein_avg_withoutReplacement`,
  `Papers.arxiv_2309_02014.vector_bernstein_avg_quantile_withoutReplacement`
* `Papers.arxiv_2309_02014.weightedNorm_inv_bernstein_withoutReplacement`
* `Papers.arxiv_2309_02014.exists_vector_bernstein_witness_fin_two`

## Source correspondence

* `proofs_appendix.tex` (compiled Appendix A under `\preprintfalse`,
  lines 685–770): `\label{lem:bernstein_ineq}` (line 701) and the concentration step of
  `\label{lem:sksvrg_local_bernstein_bound}` (line 764).

## Source notes

* In `proofs_appendix.tex` line 701,
  the second argument of `\min` inside `-\min\{\dots\}` is written `\frac{-3mt}{4R}` with a
  stray minus sign, whereas line 764 applies the intended positive linear branch `\frac{3mt}{4R}`
  (giving `\frac{4R \log(8/\delta)}{3b_g}`). Formalized here with the intended `\frac{3mt}{4R}`
  branch, sharp prefactor `4` (as well as `8`), and all `t ≥ 0` under standard Lean axioms.
-/

public section

noncomputable section

open Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2309_02014

/-! ### 1. Dimension-Free Vector Bernstein Inequalities (`lem:bernstein_ineq`) -/

section VectorBernstein

private lemma bernstein_min_le_rational {m : ℕ} (hm : 0 < m) {R ς t : ℝ} (hR : 0 < R)
    (hς : 0 < ς) (ht : 0 ≤ t) :
    min ((m : ℝ) * t ^ 2 / (4 * ς ^ 2)) (3 * (m : ℝ) * t / (4 * R)) ≤
      (((m : ℝ) * t) ^ 2 / 2) / ((m : ℝ) * ς ^ 2 + R * ((m : ℝ) * t) / 3) := by
  set μ_min := min ((m : ℝ) * t ^ 2 / (4 * ς ^ 2)) (3 * (m : ℝ) * t / (4 * R))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden_pos : 0 < (m : ℝ) * ς ^ 2 + R * ((m : ℝ) * t) / 3 :=
    add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  rw [le_div_iff₀ hden_pos]
  have h1 : μ_min * ((m : ℝ) * ς ^ 2) ≤ (m : ℝ) ^ 2 * t ^ 2 / 4 := by
    calc μ_min * ((m : ℝ) * ς ^ 2)
        ≤ ((m : ℝ) * t ^ 2 / (4 * ς ^ 2)) * ((m : ℝ) * ς ^ 2) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = (m : ℝ) ^ 2 * t ^ 2 / 4 := by field_simp [hς.ne']
  have h2 : μ_min * (R * ((m : ℝ) * t) / 3) ≤ (m : ℝ) ^ 2 * t ^ 2 / 4 := by
    calc μ_min * (R * ((m : ℝ) * t) / 3)
        ≤ (3 * (m : ℝ) * t / (4 * R)) * (R * ((m : ℝ) * t) / 3) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (m : ℝ) ^ 2 * t ^ 2 / 4 := by field_simp [hR.ne']
  linarith

private lemma log_eight_div_le_bernstein_min {m : ℕ} (hm : 0 < m) {R ς δ : ℝ} (hR : 0 < R)
    (hς : 0 < ς) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let t := Real.sqrt (4 * ς ^ 2 * Real.log (8 / δ) / m) + 4 * R * Real.log (8 / δ) / (3 * m)
    0 ≤ t ∧ Real.log (8 / δ) ≤
      min ((m : ℝ) * t ^ 2 / (4 * ς ^ 2)) (3 * (m : ℝ) * t / (4 * R)) := by
  intro t
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hl_pos : 0 < Real.log (8 / δ) :=
    lt_trans (by norm_num : (0 : ℝ) < 3 / 4) (Real.three_quarters_lt_log_eight_div hδ0 hδ1)
  have ht1_nn : 0 ≤ Real.sqrt (4 * ς ^ 2 * Real.log (8 / δ) / m) := Real.sqrt_nonneg _
  have ht2_nn : 0 ≤ 4 * R * Real.log (8 / δ) / (3 * m) := by positivity
  refine ⟨add_nonneg ht1_nn ht2_nn, le_min ?_ ?_⟩
  · have hsq : 4 * ς ^ 2 * Real.log (8 / δ) / m ≤ t ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 4 * ς ^ 2 * Real.log (8 / δ) / m)]
      exact pow_le_pow_left₀ ht1_nn (le_add_of_nonneg_right ht2_nn) 2
    calc Real.log (8 / δ)
        = (m : ℝ) * (4 * ς ^ 2 * Real.log (8 / δ) / m) / (4 * ς ^ 2) := by
          field_simp [hm_pos.ne', hς.ne']
      _ ≤ (m : ℝ) * t ^ 2 / (4 * ς ^ 2) := by gcongr
  · have hlin : 4 * R * Real.log (8 / δ) / (3 * m) ≤ t := le_add_of_nonneg_left ht1_nn
    calc Real.log (8 / δ)
        = 3 * (m : ℝ) * (4 * R * Real.log (8 / δ) / (3 * m)) / (4 * R) := by
          field_simp [hm_pos.ne', hR.ne']
      _ ≤ 3 * (m : ℝ) * t / (4 * R) := by gcongr

private lemma avg_ge_iff_sum_ge {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 0 < m) (t : ℝ) (s : E) :
    t ≤ ‖(m : ℝ)⁻¹ • s‖ ↔ (m : ℝ) * t ≤ ‖s‖ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), inv_eq_one_div,
    one_div_mul_eq_div, le_div_iff₀ hm_pos, mul_comm]

private lemma one_sub_le_probReal_le_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEMeasurable f μ) {t δ : ℝ}
    (htail : μ.real {ω | t ≤ f ω} ≤ δ) :
    1 - δ ≤ μ.real {ω | f ω ≤ t} := by
  set g := hf.mk f
  have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
  have hg_meas : MeasurableSet {ω | g ω ≤ t} := hf.measurable_mk measurableSet_Iic
  have hcongr_le : μ.real {ω | f ω ≤ t} = μ.real {ω | g ω ≤ t} :=
    measureReal_congr (hfg.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω])
  have hcongr_lt : μ.real ({ω | g ω ≤ t}ᶜ) = μ.real {ω | t < f ω} :=
    measureReal_congr
      (hfg.mono fun ω hω ↦ by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, hω])
  have hcompl : μ.real ({ω | g ω ≤ t}ᶜ) ≤ δ := by
    rw [hcongr_lt]
    calc μ.real {ω | t < f ω}
        ≤ μ.real {ω | t ≤ f ω} := measureReal_mono fun ω (hω : t < f ω) ↦ hω.le
      _ ≤ δ := htail
  rw [measureReal_compl hg_meas, probReal_univ] at hcompl
  linarith [hcongr_le]

/-- **Sharp (`4 * exp`) sample-mean vector Bernstein inequality for independent Euclidean vectors**:
refines `lem:bernstein_ineq` to prefactor `4` and all thresholds `0 ≤ t`. -/
theorem vector_bernstein_avg_indep_four {d Ω : Type*} [Fintype d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {X : Fin m → Ω → EuclideanSpace ℝ d} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i : Fin m, AEMeasurable (X i) μ) {R ς : ℝ} (hR : 0 < R) (hς : 0 < ς)
    (hX_mean : ∀ i : Fin m, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i : Fin m, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R)
    (hX_var : ∀ i : Fin m, ∫ ω, ‖X i ω‖ ^ 2 ∂μ ≤ ς ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖} ≤
      4 * Real.exp (-min ((m : ℝ) * t ^ 2 / (4 * ς ^ 2)) (3 * (m : ℝ) * t / (4 * R))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hvar_sum :
      ∑ i ∈ (Finset.univ : Finset (Fin m)), ∫ ω, ‖X i ω‖ ^ 2 ∂μ ≤ (m : ℝ) * ς ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hX_var i).trans (by simp)
  simp_rw [avg_ge_iff_sum_ge hm t]
  have htail := probReal_norm_sum_euclidean_indep_ge_le hX_ind hX_meas hR.le (by positivity)
    (fun i _ ↦ hX_mean i) (fun i _ ↦ hX_bdd i) hvar_sum (mul_nonneg hm_pos.le ht)
    (Or.inr (by positivity))
  refine htail.trans ?_
  rw [neg_div]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (bernstein_min_le_rational hm hR hς ht))) (by norm_num)

/-- **Bernstein's inequality for independent random vectors (`lem:bernstein_ineq`)**: for `0 < m`,
`0 < R`, `0 < ς`, and `0 ≤ t`,
`μ.real {ω | t ≤ ‖(m : ℝ)⁻¹ • ∑ i, X i ω‖} ≤ 8 * exp (-min (m t² / (4 ς²)) (3 m t / (4 R)))`. -/
theorem vector_bernstein_avg_indep {d Ω : Type*} [Fintype d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {X : Fin m → Ω → EuclideanSpace ℝ d} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i : Fin m, AEMeasurable (X i) μ) {R ς : ℝ} (hR : 0 < R) (hς : 0 < ς)
    (hX_mean : ∀ i : Fin m, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i : Fin m, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R)
    (hX_var : ∀ i : Fin m, ∫ ω, ‖X i ω‖ ^ 2 ∂μ ≤ ς ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖} ≤
      8 * Real.exp (-min ((m : ℝ) * t ^ 2 / (4 * ς ^ 2)) (3 * (m : ℝ) * t / (4 * R))) :=
  (vector_bernstein_avg_indep_four hm hX_ind hX_meas hR hς hX_mean hX_bdd hX_var ht).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _))

/-- **High-probability quantile bound for independent Euclidean vectors (`lem:bernstein_ineq`
quantile inversion)**: for `0 < δ ≤ 1`, the sample mean is bounded by
`√(4 ς² log(8 / δ) / m) + 4 R log(8 / δ) / (3 m)` with probability at least `1 - δ`. -/
theorem vector_bernstein_avg_quantile_indep {d Ω : Type*} [Fintype d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {X : Fin m → Ω → EuclideanSpace ℝ d} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i : Fin m, AEMeasurable (X i) μ) {R ς : ℝ} (hR : 0 < R) (hς : 0 < ς)
    (hX_mean : ∀ i : Fin m, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i : Fin m, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R)
    (hX_var : ∀ i : Fin m, ∫ ω, ‖X i ω‖ ^ 2 ∂μ ≤ ς ^ 2) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ≤
      Real.sqrt (4 * ς ^ 2 * Real.log (8 / δ) / m) + 4 * R * Real.log (8 / δ) / (3 * m)} := by
  classical
  obtain ⟨ht_nn, hmin_ge⟩ := log_eight_div_le_bernstein_min hm hR hς hδ0 hδ1
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ i : Fin m, X i ω) μ :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX_meas i
  have hf_meas : AEMeasurable (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖) μ :=
    (hsum_meas.const_smul (m : ℝ)⁻¹).norm
  refine one_sub_le_probReal_le_of_aemeasurable hf_meas ?_
  refine (vector_bernstein_avg_indep hm hX_ind hX_meas hR hς hX_mean hX_bdd hX_var ht_nn).trans ?_
  calc 8 * Real.exp (-min ((m : ℝ) * _ ^ 2 / (4 * ς ^ 2)) (3 * (m : ℝ) * _ / (4 * R)))
      ≤ 8 * Real.exp (-Real.log (8 / δ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hmin_ge)) (by norm_num)
    _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hδ0.ne']

/-- **Sharp (`4 * exp`) sample-mean vector Bernstein inequality without replacement** on any real
inner product space `E`. -/
theorem vector_bernstein_avg_withoutReplacement_four {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n m : ℕ} (hm : 0 < m)
    (e : Fin m ↪ Fin n) {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) {R ς : ℝ}
    (hR : 0 < R) (hς : 0 < ς) (v : Fin n → E) (hv_sum : ∑ j : Fin n, v j = 0)
    (hv_bdd : ∀ j : Fin n, ‖v j‖ ≤ R) (hv_var : (n : ℝ)⁻¹ * ∑ j : Fin n, ‖v j‖ ^ 2 ≤ ς ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, v (π ω (e i))‖} ≤
      4 * Real.exp (-min ((m : ℝ) * t ^ 2 / (4 * ς ^ 2)) (3 * (m : ℝ) * t / (4 * R))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hv_var_scaled : ((m : ℝ) / (n : ℝ)) * ∑ j : Fin n, ‖v j‖ ^ 2 ≤ (m : ℝ) * ς ^ 2 := by
    rw [div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left hv_var hm_pos.le
  simp_rw [avg_ge_iff_sum_ge hm t]
  have htail := probReal_norm_sum_withoutReplacement_ge_le e hπ hR.le (by positivity) v hv_sum
    hv_bdd hv_var_scaled (mul_nonneg hm_pos.le ht) (Or.inr (by positivity))
  refine htail.trans ?_
  rw [neg_div]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (bernstein_min_le_rational hm hR hς ht))) (by norm_num)

/-- **Bernstein's inequality without replacement (`lem:bernstein_ineq` without replacement)** on any
real inner product space `E`: for `0 < m`, `0 < R`, `0 < ς`, and `0 ≤ t`,
`μ.real {ω | t ≤ ‖(m : ℝ)⁻¹ • ∑ i, v (π ω (e i))‖} ≤`
`8 * exp (-min (m t² / (4 ς²)) (3 m t / (4 R)))`. -/
theorem vector_bernstein_avg_withoutReplacement {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n m : ℕ} (hm : 0 < m) (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) {R ς : ℝ} (hR : 0 < R) (hς : 0 < ς)
    (v : Fin n → E) (hv_sum : ∑ j : Fin n, v j = 0) (hv_bdd : ∀ j : Fin n, ‖v j‖ ≤ R)
    (hv_var : (n : ℝ)⁻¹ * ∑ j : Fin n, ‖v j‖ ^ 2 ≤ ς ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, v (π ω (e i))‖} ≤
      8 * Real.exp (-min ((m : ℝ) * t ^ 2 / (4 * ς ^ 2)) (3 * (m : ℝ) * t / (4 * R))) :=
  (vector_bernstein_avg_withoutReplacement_four hm e hπ hR hς v hv_sum hv_bdd hv_var ht).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _))

/-- **High-probability quantile bound without replacement** on any real inner product space `E`:
for `0 < δ ≤ 1`,
`1 - δ ≤ μ.real {ω | ‖(m : ℝ)⁻¹ • ∑ i, v (π ω (e i))‖ ≤`
`√(4 ς² log(8 / δ) / m) + 4 R log(8 / δ) / (3 m)}`. -/
theorem vector_bernstein_avg_quantile_withoutReplacement {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n m : ℕ} (hm : 0 < m)
    (e : Fin m ↪ Fin n) {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) {R ς : ℝ}
    (hR : 0 < R) (hς : 0 < ς) (v : Fin n → E) (hv_sum : ∑ j : Fin n, v j = 0)
    (hv_bdd : ∀ j : Fin n, ‖v j‖ ≤ R) (hv_var : (n : ℝ)⁻¹ * ∑ j : Fin n, ‖v j‖ ^ 2 ≤ ς ^ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | ‖(m : ℝ)⁻¹ • ∑ i : Fin m, v (π ω (e i))‖ ≤
      Real.sqrt (4 * ς ^ 2 * Real.log (8 / δ) / m) + 4 * R * Real.log (8 / δ) / (3 * m)} := by
  have _ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  obtain ⟨ht_nn, hmin_ge⟩ := log_eight_div_le_bernstein_min hm hR hς hδ0 hδ1
  set t_δ :=
    Real.sqrt (4 * ς ^ 2 * Real.log (8 / δ) / m) + 4 * R * Real.log (8 / δ) / (3 * m)
  let S_good : Set (Equiv.Perm (Fin n)) :=
    {τ | ‖(m : ℝ)⁻¹ • ∑ i : Fin m, v (τ (e i))‖ ≤ t_δ}
  have hsub :
      (π ⁻¹' S_good)ᶜ ⊆ {ω : Ω | t_δ ≤ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, v (π ω (e i))‖} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, S_good, not_le] at hω ⊢
    exact hω.le
  have hcompl : μ.real (π ⁻¹' S_good)ᶜ ≤ δ := by
    calc μ.real (π ⁻¹' S_good)ᶜ
        ≤ μ.real {ω : Ω | t_δ ≤ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, v (π ω (e i))‖} :=
          measureReal_mono hsub
      _ ≤ 8 * Real.exp (-min ((m : ℝ) * t_δ ^ 2 / (4 * ς ^ 2)) (3 * (m : ℝ) * t_δ / (4 * R))) :=
          vector_bernstein_avg_withoutReplacement hm e hπ hR hς v hv_sum hv_bdd hv_var ht_nn
      _ ≤ 8 * Real.exp (-Real.log (8 / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hmin_ge)) (by norm_num)
      _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hδ0.ne']
  rw [measureReal_compl (hπ.measurable_preimage S_good), probReal_univ] at hcompl
  change 1 - δ ≤ μ.real (π ⁻¹' S_good)
  linarith

/-- **`H⁻¹`-weighted without-replacement vector Bernstein concentration and quantile bound**
(directly applicable to `lem:sksvrg_local_bernstein_bound`): for positive definite
`H : Matrix (Fin p) (Fin p) ℝ`, centered finite population `v : Fin n → EuclideanSpace ℝ (Fin p)`
with `Matrix.weightedNorm H⁻¹ (v j) ≤ R` and `(n)⁻¹ * ∑ j, Matrix.weightedNorm H⁻¹ (v j) ^ 2 ≤ ς²`,
provides both the exponential tail bound (`0 ≤ t`) and the `1 - δ` quantile bound (`0 < δ ≤ 1`)
for `miniBatchAvg v (permBatch e (π ω))`. -/
theorem weightedNorm_inv_bernstein_withoutReplacement {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m p : ℕ} (hm : 0 < m) (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef) {R ς : ℝ} (hR : 0 < R) (hς : 0 < ς)
    (v : Fin n → EuclideanSpace ℝ (Fin p)) (hv_sum : ∑ j : Fin n, v j = 0)
    (hv_bdd : ∀ j : Fin n, Matrix.weightedNorm H⁻¹ (v j) ≤ R)
    (hv_var : (n : ℝ)⁻¹ * ∑ j : Fin n, Matrix.weightedNorm H⁻¹ (v j) ^ 2 ≤ ς ^ 2) :
    (∀ {t : ℝ}, 0 ≤ t →
      μ.real {ω | t ≤ Matrix.weightedNorm H⁻¹ (miniBatchAvg v (permBatch e (π ω)))} ≤
        8 * Real.exp (-min ((m : ℝ) * t ^ 2 / (4 * ς ^ 2)) (3 * (m : ℝ) * t / (4 * R)))) ∧
    (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      1 - δ ≤ μ.real {ω | Matrix.weightedNorm H⁻¹ (miniBatchAvg v (permBatch e (π ω))) ≤
        Real.sqrt (4 * ς ^ 2 * Real.log (8 / δ) / m) +
          4 * R * Real.log (8 / δ) / (3 * m)}) := by
  let L := ((CFC.sqrt H)⁻¹).toEuclideanLin
  let u : Fin n → EuclideanSpace ℝ (Fin p) := fun j ↦ L (v j)
  have hu_sum : ∑ j : Fin n, u j = 0 := by
    change ∑ j : Fin n, L (v j) = 0; rw [← map_sum, hv_sum, map_zero]
  have hu_bdd (j : Fin n) : ‖u j‖ ≤ R := by
    simpa only [u, L, ← weightedNorm_inv_eq_norm_inv_sqrt hH (v j)] using hv_bdd j
  have hu_var : (n : ℝ)⁻¹ * ∑ j : Fin n, ‖u j‖ ^ 2 ≤ ς ^ 2 := by
    simpa only [u, L, ← weightedNorm_inv_eq_norm_inv_sqrt hH] using hv_var
  have hnorm_eq (ω : Ω) :
      Matrix.weightedNorm H⁻¹ (miniBatchAvg v (permBatch e (π ω))) =
        ‖(m : ℝ)⁻¹ • ∑ i : Fin m, u (π ω (e i))‖ := by
    rw [weightedNorm_inv_eq_norm_inv_sqrt hH, miniBatchAvg_permBatch, map_smul, map_sum]
  simp_rw [hnorm_eq]
  exact ⟨fun ht ↦ vector_bernstein_avg_withoutReplacement hm e hπ hR hς u hu_sum hu_bdd hu_var ht,
    fun hδ0 hδ1 ↦
      vector_bernstein_avg_quantile_withoutReplacement hm e hπ hR hς u hu_sum hu_bdd hu_var
        hδ0 hδ1⟩

end VectorBernstein

/-! ### 2. Concrete `Fin 2` Non-Vacuity Witness -/

section Witnesses

private def witnessPermFin2Equiv : Fin 2 ≃ Equiv.Perm (Fin 2) where
  toFun := ![1, Equiv.swap 0 1]
  invFun p := p 0
  left_inv i := by fin_cases i <;> decide
  right_inv p := by
    ext j
    have hne : p 1 ≠ p 0 := fun h ↦ absurd (p.injective h) (by decide)
    rcases (by omega : p 0 = 0 ∨ p 0 = 1) with h | h
    · have h1 : p 1 = 1 := by omega
      fin_cases j <;> simp [h, h1]
    · have h1 : p 1 = 0 := by omega
      fin_cases j <;> simp [h, h1]

/-- **Concrete `Fin 2` non-vacuity witness** simultaneously verifying:
1. `vector_bernstein_avg_quantile_indep` on the uniform product space `Fin 2 → Fin 2` with
   independent nonzero mean-zero random vectors `X i ω = ![1, -1] (ω i) • e_i` in
   `EuclideanSpace ℝ (Fin 2)` at `R = 1`, `ς = 1`, and `δ = 1 / 2`; and
2. `weightedNorm_inv_bernstein_withoutReplacement` on anisotropic `H = Matrix.diagonal ![2, 8]`
   (`H ≠ 1`), nontrivial centered `v : Fin 2 → EuclideanSpace ℝ (Fin 2)` (`v 0 ≠ v 1`), uniform
   permutation measure on `Fin 2`, `R = 1`, `ς = 1`, and `δ = 1 / 2`. -/
theorem exists_vector_bernstein_witness_fin_two :
    ∃ (μ₁ : Measure (Fin 2 → Fin 2)) (X : Fin 2 → (Fin 2 → Fin 2) → EuclideanSpace ℝ (Fin 2))
      (μ₂ : Measure (Fin 2)) (π : Fin 2 → Equiv.Perm (Fin 2))
      (H : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      let emb : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
      IsProbabilityMeasure μ₁ ∧ iIndepFun X μ₁ ∧ (∀ i, AEMeasurable (X i) μ₁) ∧
        (∀ i ω, X i ω ≠ 0) ∧ (∀ i, ∫ ω, X i ω ∂μ₁ = 0) ∧
        (∀ i, ∀ᵐ ω ∂μ₁, ‖X i ω‖ ≤ (1 : ℝ)) ∧
        (∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ₁ ≤ (1 : ℝ) ^ 2) ∧
        1 - (1 / 2 : ℝ) ≤ μ₁.real {ω | ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, X i ω‖ ≤
          Real.sqrt (4 * 1 ^ 2 * Real.log (8 / (1 / 2 : ℝ)) / 2) +
            4 * 1 * Real.log (8 / (1 / 2 : ℝ)) / (3 * 2)} ∧
        H = Matrix.diagonal ![2, 8] ∧ H.PosDef ∧ H ≠ 1 ∧
        IsUniformFintype π μ₂ ∧ v 0 ≠ v 1 ∧ ∑ j : Fin 2, v j = 0 ∧
        (∀ j, Matrix.weightedNorm H⁻¹ (v j) ≤ (1 : ℝ)) ∧
        (2 : ℝ)⁻¹ * ∑ j : Fin 2, Matrix.weightedNorm H⁻¹ (v j) ^ 2 ≤ (1 : ℝ) ^ 2 ∧
        1 - (1 / 2 : ℝ) ≤ μ₂.real {ω |
          Matrix.weightedNorm H⁻¹ (miniBatchAvg v (permBatch emb (π ω))) ≤
            Real.sqrt (4 * 1 ^ 2 * Real.log (8 / (1 / 2 : ℝ)) / 1) +
              4 * 1 * Real.log (8 / (1 / 2 : ℝ)) / (3 * 1)} := by
  let ν : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hν : IsUniformFintype (id : Fin 2 → Fin 2) ν :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [ν]⟩
  have hν_prob : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let μ₁ : Measure (Fin 2 → Fin 2) := Measure.pi fun _ : Fin 2 ↦ ν
  have hμ₁_prob : IsProbabilityMeasure μ₁ := inferInstance
  let σ : Fin 2 → (Fin 2 → Fin 2) → Fin 2 := fun i ω ↦ ω i
  have hσ_ind : iIndepFun σ μ₁ :=
    iIndepFun_pi (X := fun (_ : Fin 2) ↦ (id : Fin 2 → Fin 2)) (fun _ ↦ aemeasurable_id)
  have hσ_unif (i : Fin 2) : IsUniformFintype (σ i) μ₁ := isUniformFintype_iff.mpr
    ⟨fun a ↦ (measurable_pi_apply i) (measurableSet_singleton a), fun a ↦ by
      rw [(measurePreserving_eval (fun _ ↦ ν) i).measure_preimage
        (measurableSet_singleton a).nullMeasurableSet]
      simpa [Fintype.card_fin] using hν.measure_preimage_singleton a⟩
  let f : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun i k ↦ (![1, -1] : Fin 2 → ℝ) k • EuclideanSpace.single i (1 : ℝ)
  let X : Fin 2 → (Fin 2 → Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ f i (σ i ω)
  have hX_ind : iIndepFun X μ₁ := hσ_ind.comp f (fun i ↦ measurable_of_finite (f i))
  have hX_meas (i : Fin 2) : AEMeasurable (X i) μ₁ :=
    ((measurable_of_finite (f i)).comp (hσ_unif i).measurable_of_discrete).aemeasurable
  have hX_norm (i : Fin 2) (ω : Fin 2 → Fin 2) : ‖X i ω‖ = 1 := by
    dsimp only [X, f]
    rw [norm_smul]
    rcases (by omega : σ i ω = 0 ∨ σ i ω = 1) with hk | hk <;> simp [hk]
  have hX_ne (i : Fin 2) (ω : Fin 2 → Fin 2) : X i ω ≠ 0 := fun h ↦ by
    simpa [h] using hX_norm i ω
  have hX_mean (i : Fin 2) : ∫ ω, X i ω ∂μ₁ = 0 := by
    rw [(hσ_unif i).integral_comp (f i), Fintype.card_fin, Fin.sum_univ_two]
    simp [f]
  have hX_bdd (i : Fin 2) : ∀ᵐ ω ∂μ₁, ‖X i ω‖ ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun ω ↦ (hX_norm i ω).le
  have hX_var (i : Fin 2) : ∫ ω, ‖X i ω‖ ^ 2 ∂μ₁ ≤ (1 : ℝ) ^ 2 := by
    simp [hX_norm]
  have hq_ind := vector_bernstein_avg_quantile_indep (by decide : 0 < 2) hX_ind hX_meas
    zero_lt_one zero_lt_one hX_mean hX_bdd hX_var (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  let μ₂ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let π : Fin 2 → Equiv.Perm (Fin 2) := witnessPermFin2Equiv
  have hπ : IsUniformFintype π μ₂ := by
    have hid : IsUniformFintype (id : Fin 2 → Fin 2) μ₂ :=
      isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ₂]⟩
    simpa only [Function.comp_id] using hid.comp_equiv witnessPermFin2Equiv
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 8]
  have hH : H.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hH_ne : H ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [H] at h00
  let v₀ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (2 : ℝ)
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![v₀, -v₀]
  have hv_ne : v 0 ≠ v 1 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
    simp [v, v₀] at h0
    norm_num at h0
  have hv_sum : ∑ j : Fin 2, v j = 0 := by simp [v, Fin.sum_univ_two]
  have hH_inv : H⁻¹ = Matrix.diagonal ![1 / 2, 1 / 8] := by
    apply inv_eq_right_inv
    dsimp only [H]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> norm_num
    · simp [hij]
  have hv_norm_sq (j : Fin 2) : Matrix.weightedNorm H⁻¹ (v j) ^ 2 = 1 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hH.inv.posSemidef, hH_inv]
    fin_cases j <;>
      simp [v, v₀, toEuclideanLin, mulVec, dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hv_bdd (j : Fin 2) : Matrix.weightedNorm H⁻¹ (v j) ≤ 1 := by
    have hsq : Matrix.weightedNorm H⁻¹ (v j) ^ 2 ≤ 1 ^ 2 := by rw [hv_norm_sq j]; norm_num
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one hsq
  have hv_var : (2 : ℝ)⁻¹ * ∑ j : Fin 2, Matrix.weightedNorm H⁻¹ (v j) ^ 2 ≤ 1 ^ 2 := by
    rw [Fin.sum_univ_two, hv_norm_sq 0, hv_norm_sq 1]; norm_num
  let emb : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
  have hbern : 1 - (1 / 2 : ℝ) ≤ μ₂.real {ω |
      Matrix.weightedNorm H⁻¹ (miniBatchAvg v (permBatch emb (π ω))) ≤
        Real.sqrt (4 * 1 ^ 2 * Real.log (8 / (1 / 2 : ℝ)) / 1) +
          4 * 1 * Real.log (8 / (1 / 2 : ℝ)) / (3 * 1)} := by
    simpa only [Nat.cast_one] using
      (weightedNorm_inv_bernstein_withoutReplacement (by decide : 0 < 1) emb hπ hH
        zero_lt_one zero_lt_one v hv_sum hv_bdd hv_var).2 (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
  exact ⟨μ₁, X, μ₂, π, H, v, hμ₁_prob, hX_ind, hX_meas, hX_ne, hX_mean, hX_bdd, hX_var,
    hq_ind, rfl, hH, hH_ne, hπ, hv_ne, hv_sum, hv_bdd, hv_var, hbern⟩

end Witnesses

end Papers.arxiv_2309_02014

end
