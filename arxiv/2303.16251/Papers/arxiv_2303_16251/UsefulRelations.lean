module

/- Source paper attribution (adapted work):
   Title: Function Approximation with Randomly Initialized Neural Networks for Approximate
          Model Reference Adaptive Control
   Creators: Tyler Lekang, Andrew Lamperski
   Source: arXiv:2303.16251 (v1, 2023-03-28), https://arxiv.org/abs/2303.16251
   Copyright: Copyright © 2023 Tyler Lekang, Andrew Lamperski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Papers.arxiv_2303_16251.Background

import Mathlib.Probability.Independence.Integration

/-!
# Useful Analytical, Variance, Concentration, and Convex-Hull Relations

Formalizes Appendix A.1 (`\label{app:apx:useful}`) and Remark 2 of `arXiv:2303.16251v1`:
norm-difference bounds for differently scaled functions, exact and upper sample-average variance
identities in $L^2(\mathcal{B}, \bar\mu_{\mathcal{B}})$, one-sided and strict high-probability
McDiarmid concentration bounds on product probability spaces, and Maurey's Hilbert-space convex-hull
approximation lemma together with the parameter-independent coefficient-sum bound for convex
combinations of ridge neurons.

## Main declarations

* `Papers.arxiv_2303_16251.norm_smul_sub_smul_le`,
  `Papers.arxiv_2303_16251.l2UnifNorm_smul_sub_smul_le`: norm difference for functions with
  different scalar coefficients (`\label{eq:appApx:normDiffCoef}`).
* `Papers.arxiv_2303_16251.sampleAvgFun`,
  `Papers.arxiv_2303_16251.integral_l2UnifNorm_sq_sampleAvgFun_sub`,
  `Papers.arxiv_2303_16251.integral_l2UnifNorm_sq_sampleAvgFun_sub_le`,
  `Papers.arxiv_2303_16251.integral_l2UnifNorm_sampleAvgFun_sub_le`: sample-average variance
  identity and expected $L^2(\mathcal{B}, \bar\mu_{\mathcal{B}})$ variation bounds
  (`\label{eq:appApx:varBnd}`).
* `Papers.arxiv_2303_16251.mcdiarmid_sub_integral_ge_le`,
  `Papers.arxiv_2303_16251.mcdiarmid_sub_integral_ge_lt`,
  `Papers.arxiv_2303_16251.one_sub_lt_measureReal_le_of_hasBoundedDifferences`: McDiarmid's
  inequality and strict high-probability upper tail bound (`\label{sec:app:McDInq}`,
  `\label{eq:appApx:McDIneq}`).
* `Papers.arxiv_2303_16251.exists_avg_dist_sq_le_of_lt_of_mem_closure_convexHull`,
  `Papers.arxiv_2303_16251.exists_mem_convexHull_norm_sub_sq_le`,
  `Papers.arxiv_2303_16251.exists_baseApprox_sum_abs_le_of_convexComb`: Maurey's convex-hull
  approximation lemma (`\label{lem:appApx:convComb}`) and convex-combination coefficient bound
  (`random.tex:207–220`).

## Source correspondence

* `\label{eq:appApx:normDiffCoef}` (`appendix.tex:65–75`, `arXiv:2303.16251v1`):
  `norm_smul_sub_smul_le`, `l2UnifNorm_smul_sub_smul_le`.
* `\label{eq:appApx:varBnd}` (`appendix.tex:77–101`): `sampleAvgFun`,
  `integral_l2UnifNorm_sq_sampleAvgFun_sub`, `integral_l2UnifNorm_sq_sampleAvgFun_sub_le`,
  `integral_l2UnifNorm_sampleAvgFun_sub_le`.
* `\label{sec:app:McDInq}`, `\label{eq:appApx:McDIneq}` (`appendix.tex:103–118`):
  `mcdiarmid_sub_integral_ge_le`, `mcdiarmid_sub_integral_ge_lt`,
  `one_sub_lt_measureReal_le_of_hasBoundedDifferences`.
* `\label{lem:appApx:convComb}` (`appendix.tex:120–156`) and Remark 2 (`random.tex:207–220`):
  `exists_avg_dist_sq_le_of_lt_of_mem_closure_convexHull`,
  `exists_mem_convexHull_norm_sub_sq_le`, `exists_baseApprox_sum_abs_le_of_convexComb`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2303_16251

section UsefulRelations

/-- Norm bound for differences of scaled elements in a real seminormed space:
`‖a • f - b • g‖ ≤ |a| * ‖f - g‖ + |b - a| * ‖g‖`. -/
theorem norm_smul_sub_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (f g : E) : ‖a • f - b • g‖ ≤ |a| * ‖f - g‖ + |b - a| * ‖g‖ := by
  have hsplit : a • f - b • g = a • (f - g) - (b - a) • g := by rw [smul_sub, sub_smul]; abel
  rw [hsplit]; exact (norm_sub_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs, le_rfl])

/-- `l2UnifNorm` specialization of `norm_smul_sub_smul_le` on `L²(uniformProb B)`. -/
theorem l2UnifNorm_smul_sub_smul_le {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (uniformProb B)) (hg : MemLp g 2 (uniformProb B)) (a b : ℝ) :
    l2UnifNorm B (fun x ↦ a * f x - b * g x) ≤
      |a| * l2UnifNorm B (fun x ↦ f x - g x) + |b - a| * l2UnifNorm B g := by
  have hcomb : MemLp (a • f - b • g) 2 (uniformProb B) := (hf.const_smul a).sub (hg.const_smul b)
  have hdiff : MemLp (f - g) 2 (uniformProb B) := hf.sub hg
  change l2UnifNorm B (a • f - b • g) ≤ |a| * l2UnifNorm B (f - g) + |b - a| * l2UnifNorm B g
  rw [← norm_toLp_eq_l2UnifNorm hcomb, ← norm_toLp_eq_l2UnifNorm hdiff,
    ← norm_toLp_eq_l2UnifNorm hg, MemLp.toLp_sub (hf.const_smul a) (hg.const_smul b),
    MemLp.toLp_const_smul, MemLp.toLp_const_smul, MemLp.toLp_sub hf hg]
  exact norm_smul_sub_smul_le a b (hf.toLp f) (hg.toLp g)

/-- Sample-average function `(R : ℝ)⁻¹ * ∑ j : Fin R, F (ω j) x` of `R` random functions indexed by
`ω : Fin R → Ω`. -/
def sampleAvgFun {Ω : Type*} {n R : ℕ} (F : Ω → EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : Fin R → Ω) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (R : ℝ)⁻¹ * ∑ j : Fin R, F (ω j) x
theorem sampleAvgFun_def {Ω : Type*} {n R : ℕ} (F : Ω → EuclideanSpace ℝ (Fin n) → ℝ) :
    sampleAvgFun F = fun (ω : Fin R → Ω) x ↦ (R : ℝ)⁻¹ * ∑ j : Fin R, F (ω j) x := by rfl
@[simp, grind =] theorem sampleAvgFun_apply {Ω : Type*} {n R : ℕ}
    (F : Ω → EuclideanSpace ℝ (Fin n) → ℝ) (ω : Fin R → Ω) (x : EuclideanSpace ℝ (Fin n)) :
    sampleAvgFun F ω x = (R : ℝ)⁻¹ * ∑ j : Fin R, F (ω j) x := by rfl

private lemma measurable_sampleAvgFun_uncurry {Ω : Type*} [MeasurableSpace Ω] {n R : ℕ}
    {F : Ω → EuclideanSpace ℝ (Fin n) → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : (Fin R → Ω) × EuclideanSpace ℝ (Fin n) ↦ sampleAvgFun F p.1 p.2) := by
  refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).const_mul (R : ℝ)⁻¹
  have hcoord : Measurable (fun p : (Fin R → Ω) × EuclideanSpace ℝ (Fin n) ↦ (p.1 j, p.2)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  exact hF.comp hcoord

/-- Joint measurability of `F` implies measurability of `ω ↦ l2UnifNorm B (F ω)`. -/
theorem measurable_l2UnifNorm {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin n))) {F : Ω → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable (Function.uncurry F)) : Measurable (fun ω ↦ l2UnifNorm B (F ω)) := by
  simp_rw [l2UnifNorm_def]
  exact Real.continuous_sqrt.measurable.comp
    (hF.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

/-- Joint measurability of `F` implies measurability of the sample-average `L²(uniformProb B)`
deviation `ω ↦ l2UnifNorm B (fun x ↦ sampleAvgFun F ω x - ∫ ω', F ω' x ∂ν)`. -/
theorem measurable_l2UnifNorm_sampleAvgFun_sub {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {n R : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin n))) {F : Ω → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun ω : Fin R → Ω ↦
      l2UnifNorm B (fun x ↦ sampleAvgFun F ω x - ∫ ω', F ω' x ∂ν)) :=
  measurable_l2UnifNorm B <| (measurable_sampleAvgFun_uncurry hF).sub
    (hF.stronglyMeasurable.integral_prod_left.measurable.comp measurable_snd)

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
      have ha := hf a (Finset.mem_insert_self a s)
      have hs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert has]
      rw [integral_add ha (integrable_finset_sum_real s hs), ih hs]

private lemma integral_sq_sub_mean {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Integrable g μ)
    (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ) :
    ∫ x, (g x - ∫ y, g y ∂μ) ^ 2 ∂μ = (∫ x, (g x) ^ 2 ∂μ) - (∫ y, g y ∂μ) ^ 2 := by
  set m : ℝ := ∫ y, g y ∂μ
  have h1 : Integrable (fun x ↦ (g x) ^ 2 - (2 * m) * g x) μ := hg2.sub (hg.const_mul (2 * m))
  have hexp : (fun x ↦ (g x - m) ^ 2) =
      fun x ↦ ((g x) ^ 2 - (2 * m) * g x) + m ^ 2 := funext fun _ ↦ by ring
  rw [hexp, integral_add h1 (integrable_const (m ^ 2)),
    integral_sub hg2 (hg.const_mul (2 * m)), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul, m]; ring

private lemma abs_sampleAvgFun_sub_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {n R : ℕ} (hR : 0 < R)
    {F : Ω → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {K : ℝ}
    (hFK : ∀ ω', |F ω' x| ≤ K) (ω : Fin R → Ω) :
    |sampleAvgFun F ω x - ∫ ω', F ω' x ∂ν| ≤ 2 * K := by
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hμ_le : |∫ ω', F ω' x ∂ν| ≤ K := by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const
        (ae_of_all ν fun ω' ↦ (Real.norm_eq_abs _).trans_le (hFK ω'))
  have havg_le : |sampleAvgFun F ω x| ≤ K := by
    rw [sampleAvgFun_apply, abs_mul, abs_of_pos (inv_pos.mpr hR_pos)]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hFK (ω j))) (inv_nonneg.mpr hR_pos.le)).trans_eq <| by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        exact inv_mul_cancel_left₀ hR_pos.ne' K
  exact (abs_sub _ _).trans ((add_le_add havg_le hμ_le).trans_eq (two_mul K).symm)

private lemma integral_sq_sampleAvg_scalar {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {R : ℕ} (hR : 0 < R)
    {Y : Ω → ℝ} (hY_meas : Measurable Y) {K : ℝ} (hY_bd : ∀ ω, |Y ω| ≤ K) :
    ∫ ω : Fin R → Ω, ((R : ℝ)⁻¹ * (∑ j : Fin R, Y (ω j)) - ∫ ω', Y ω' ∂ν) ^ 2
        ∂Measure.pi (fun _ : Fin R ↦ ν) =
      (R : ℝ)⁻¹ * ((∫ ω', (Y ω') ^ 2 ∂ν) - (∫ ω', Y ω' ∂ν) ^ 2) := by
  set π : Measure (Fin R → Ω) := Measure.pi (fun _ : Fin R ↦ ν)
  set m : ℝ := ∫ ω', Y ω' ∂ν
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hY_int : Integrable Y ν :=
    (integrable_const K).mono' hY_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hY_bd ω)
  have hY2_int : Integrable (fun ω ↦ (Y ω) ^ 2) ν :=
    (integrable_const (K ^ 2)).mono' (hY_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hY_bd ω) 2)
  set Z : Fin R → (Fin R → Ω) → ℝ := fun j ω ↦ Y (ω j) - m
  have hZ_meas : ∀ j : Fin R, Measurable (Z j) :=
    fun j ↦ (hY_meas.comp (measurable_pi_apply j)).sub measurable_const
  have hZ_bd : ∀ j ω, |Z j ω| ≤ K + |m| := fun j ω ↦
    (abs_sub _ _).trans (add_le_add (hY_bd (ω j)) le_rfl)
  have hZ_mul_int : ∀ j k, Integrable (fun ω ↦ Z j ω * Z k ω) π := fun j k ↦
    (integrable_const ((K + |m|) ^ 2)).mono' ((hZ_meas j).mul (hZ_meas k)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hZ_bd j ω) (hZ_bd k ω) (abs_nonneg _)
          (add_nonneg ((abs_nonneg _).trans (hY_bd (ω j))) (abs_nonneg m)))
  have hrewrite : ∀ ω : Fin R → Ω,
      ((R : ℝ)⁻¹ * (∑ j : Fin R, Y (ω j)) - m) ^ 2 =
        ((R : ℝ)⁻¹) ^ 2 * ∑ j : Fin R, ∑ k : Fin R, Z j ω * Z k ω := fun ω ↦ by
    have hlin : (R : ℝ)⁻¹ * (∑ j : Fin R, Y (ω j)) - m = (R : ℝ)⁻¹ * ∑ j : Fin R, Z j ω := by
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hR_ne]
    rw [hlin, mul_pow, sq (∑ j : Fin R, Z j ω), Finset.sum_mul_sum]
  simp_rw [hrewrite]
  rw [integral_const_mul, integral_finset_sum_real Finset.univ fun j _ ↦
    integrable_finset_sum_real Finset.univ fun k _ ↦ hZ_mul_int j k]
  have hiindep : iIndepFun Z π :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ u ↦ Y u - m)
      fun _ ↦ hY_meas.sub measurable_const
  have heval : ∀ (j : Fin R) (φ : Ω → ℝ), Measurable φ →
      (∫ ω, φ (ω j) ∂π) = ∫ ω', φ ω' ∂ν := fun j φ hφ ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin R ↦ ν) j
    rw [← hmp.map_eq, integral_map (measurable_pi_apply j).aemeasurable hφ.aestronglyMeasurable]
  have hZ_mean : ∀ j : Fin R, ∫ ω, Z j ω ∂π = 0 := fun j ↦ by
    rw [heval j (fun u ↦ Y u - m) (hY_meas.sub measurable_const),
      integral_sub hY_int (integrable_const m)]
    simp [m]
  have hdiag : ∀ j : Fin R, ∫ ω, Z j ω * Z j ω ∂π = (∫ ω', (Y ω') ^ 2 ∂ν) - m ^ 2 := fun j ↦ by
    rw [heval j (fun u ↦ (Y u - m) * (Y u - m))
      ((hY_meas.sub measurable_const).mul (hY_meas.sub measurable_const))]
    simp_rw [← sq]; exact integral_sq_sub_mean hY_int hY2_int
  have hrow : ∀ j : Fin R,
      ∫ ω, (∑ k : Fin R, Z j ω * Z k ω) ∂π = (∫ ω', (Y ω') ^ 2 ∂ν) - m ^ 2 := fun j ↦ by
    rw [integral_finset_sum_real Finset.univ fun k _ ↦ hZ_mul_int j k, Finset.sum_eq_single j]
    · exact hdiag j
    · intro k _ hkj
      rw [IndepFun.integral_fun_mul_eq_mul_integral (hiindep.indepFun hkj.symm)
        (hZ_meas j).aestronglyMeasurable (hZ_meas k).aestronglyMeasurable, hZ_mean j, zero_mul]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  simp_rw [hrow]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hR_ne]

/-- **Exact sample-average `L²(uniformProb B)` variance identity**: for `R` independent draws from a
probability measure `ν` and a jointly measurable map `F` uniformly bounded on `Ω × B`,
`𝔼[‖F̄_R - 𝔼[F]‖_B ^ 2] = R⁻¹ * (𝔼[‖F‖_B ^ 2] - ‖𝔼[F]‖_B ^ 2)`. -/
theorem integral_l2UnifNorm_sq_sampleAvgFun_sub {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {n R : ℕ} (hR : 0 < R)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    {F : Ω → EuclideanSpace ℝ (Fin n) → ℝ} (hF_meas : Measurable (Function.uncurry F))
    {M : ℝ} (hF_bd : ∀ ω, ∀ x ∈ B, |F ω x| ≤ M) :
    ∫ ω, (l2UnifNorm B (fun x ↦ sampleAvgFun F ω x - ∫ ω', F ω' x ∂ν)) ^ 2
        ∂Measure.pi (fun _ : Fin R ↦ ν) =
      (R : ℝ)⁻¹ * ((∫ ω, (l2UnifNorm B (F ω)) ^ 2 ∂ν) -
        (l2UnifNorm B (fun x ↦ ∫ ω', F ω' x ∂ν)) ^ 2) := by
  set π : Measure (Fin R → Ω) := Measure.pi (fun _ : Fin R ↦ ν)
  set μB : Measure (EuclideanSpace ℝ (Fin n)) := uniformProb B
  set K : ℝ := max 0 M
  have hF_K : ∀ ω, ∀ x ∈ B, |F ω x| ≤ K := fun ω x hx ↦ (hF_bd ω x hx).trans (le_max_right 0 M)
  set μF : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∫ ω', F ω' x ∂ν
  have hμF_meas : Measurable μF := hF_meas.stronglyMeasurable.integral_prod_left.measurable
  have hμF_bd : ∀ x ∈ B, |μF x| ≤ K := fun x hx ↦ by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const
        (ae_of_all ν fun ω' ↦ (Real.norm_eq_abs _).trans_le (hF_K ω' x hx))
  have hae_B : ∀ᵐ x ∂μB, x ∈ B := by
    rw [show μB = uniformProb B from rfl, uniformProb_def]
    exact ProbabilityTheory.ae_cond_mem hB
  have hG_meas : Measurable (fun p : (Fin R → Ω) × EuclideanSpace ℝ (Fin n) ↦
      (sampleAvgFun F p.1 p.2 - μF p.2) ^ 2) :=
    ((measurable_sampleAvgFun_uncurry hF_meas).sub (hμF_meas.comp measurable_snd)).pow_const 2
  have hG_prod_int : Integrable (fun p : (Fin R → Ω) × EuclideanSpace ℝ (Fin n) ↦
      (sampleAvgFun F p.1 p.2 - μF p.2) ^ 2) (π.prod μB) := by
    refine (integrable_const ((2 * K) ^ 2)).mono' hG_meas.aestronglyMeasurable ?_
    have hae_snd : ∀ᵐ p ∂π.prod μB, p.2 ∈ B :=
      MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_B
    filter_upwards [hae_snd] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_sampleAvgFun_sub_integral_le ν hR (fun ω' ↦ hF_K ω' p.2 hp) p.1) 2
  simp_rw [l2UnifNorm_sq]
  rw [integral_integral_swap hG_prod_int]
  have hcongr : (fun x ↦ ∫ ω, (sampleAvgFun F ω x - μF x) ^ 2 ∂π) =ᵐ[μB]
      fun x ↦ (R : ℝ)⁻¹ * ((∫ ω', (F ω' x) ^ 2 ∂ν) - (μF x) ^ 2) :=
    hae_B.mono fun x hx ↦ integral_sq_sampleAvg_scalar ν hR
      (hF_meas.comp (measurable_id.prodMk measurable_const)) (fun ω ↦ hF_K ω x hx)
  rw [integral_congr_ae hcongr, integral_const_mul]; congr 1
  have hF2_prod_int : Integrable (fun p : Ω × EuclideanSpace ℝ (Fin n) ↦ (F p.1 p.2) ^ 2)
      (ν.prod μB) := by
    refine (integrable_const (K ^ 2)).mono' (hF_meas.pow_const 2).aestronglyMeasurable ?_
    have hae_snd : ∀ᵐ p ∂ν.prod μB, p.2 ∈ B :=
      MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_B
    filter_upwards [hae_snd] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF_K p.1 p.2 hp) 2
  have hμF2_int : Integrable (fun x ↦ (μF x) ^ 2) μB :=
    (integrable_const (K ^ 2)).mono' (hμF_meas.pow_const 2).aestronglyMeasurable
      (hae_B.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hμF_bd x hx) 2)
  rw [integral_sub hF2_prod_int.integral_prod_right hμF2_int,
    ← integral_integral_swap hF2_prod_int]

/-- **Sample-average `L²(uniformProb B)` mean-square deviation upper bound**:
`𝔼[‖F̄_R - 𝔼[F]‖_B ^ 2] ≤ R⁻¹ * 𝔼[‖F‖_B ^ 2]`. -/
theorem integral_l2UnifNorm_sq_sampleAvgFun_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {n R : ℕ} (hR : 0 < R)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    {F : Ω → EuclideanSpace ℝ (Fin n) → ℝ} (hF_meas : Measurable (Function.uncurry F))
    {M : ℝ} (hF_bd : ∀ ω, ∀ x ∈ B, |F ω x| ≤ M) :
    ∫ ω, (l2UnifNorm B (fun x ↦ sampleAvgFun F ω x - ∫ ω', F ω' x ∂ν)) ^ 2
        ∂Measure.pi (fun _ : Fin R ↦ ν) ≤
      (R : ℝ)⁻¹ * ∫ ω, (l2UnifNorm B (F ω)) ^ 2 ∂ν := by
  rw [integral_l2UnifNorm_sq_sampleAvgFun_sub ν hR hB hF_meas hF_bd]
  exact mul_le_mul_of_nonneg_left
    (sub_le_self _ (sq_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg R))

/-- **Sample-average expected `L²(uniformProb B)` deviation bound**:
`𝔼[‖F̄_R - 𝔼[F]‖_B] ≤ (√R)⁻¹ * √(𝔼[‖F‖_B ^ 2])`. -/
theorem integral_l2UnifNorm_sampleAvgFun_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {n R : ℕ} (hR : 0 < R)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    {F : Ω → EuclideanSpace ℝ (Fin n) → ℝ} (hF_meas : Measurable (Function.uncurry F))
    {M : ℝ} (hF_bd : ∀ ω, ∀ x ∈ B, |F ω x| ≤ M) :
    ∫ ω, l2UnifNorm B (fun x ↦ sampleAvgFun F ω x - ∫ ω', F ω' x ∂ν)
        ∂Measure.pi (fun _ : Fin R ↦ ν) ≤
      (Real.sqrt R)⁻¹ * Real.sqrt (∫ ω, (l2UnifNorm B (F ω)) ^ 2 ∂ν) := by
  set π : Measure (Fin R → Ω) := Measure.pi (fun _ : Fin R ↦ ν)
  set H : (Fin R → Ω) → ℝ :=
    fun ω ↦ l2UnifNorm B (fun x ↦ sampleAvgFun F ω x - ∫ ω', F ω' x ∂ν)
  set K : ℝ := max 0 M
  have hK0 : 0 ≤ K := le_max_left 0 M
  have hH_meas : Measurable H := measurable_l2UnifNorm_sampleAvgFun_sub ν B hF_meas
  have hH_bd : ∀ ω, H ω ≤ 2 * K := fun ω ↦
    l2UnifNorm_le_of_abs_le hB (by positivity) fun x hx ↦
      abs_sampleAvgFun_sub_integral_le ν hR
        (fun ω' ↦ (hF_bd ω' x hx).trans (le_max_right 0 M)) ω
  have hH_int : Integrable H π :=
    (integrable_const (2 * K)).mono' hH_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (l2UnifNorm_nonneg _ _)).trans_le (hH_bd ω))
  have hH2_int : Integrable (fun ω ↦ (H ω) ^ 2) π :=
    (integrable_const ((2 * K) ^ 2)).mono' (hH_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (pow_le_pow_left₀ (l2UnifNorm_nonneg _ _) (hH_bd ω) 2))
  set mH : ℝ := ∫ ω, H ω ∂π
  have hmH_nonneg : 0 ≤ mH := integral_nonneg fun _ ↦ l2UnifNorm_nonneg _ _
  have hjensen : mH ^ 2 ≤ ∫ ω, (H ω) ^ 2 ∂π := by
    have hvar : 0 ≤ ∫ ω, (H ω - mH) ^ 2 ∂π := integral_nonneg fun _ ↦ sq_nonneg _
    rw [integral_sq_sub_mean hH_int hH2_int] at hvar; linarith
  have hsq_le : mH ^ 2 ≤ (R : ℝ)⁻¹ * ∫ ω, (l2UnifNorm B (F ω)) ^ 2 ∂ν :=
    hjensen.trans (integral_l2UnifNorm_sq_sampleAvgFun_sub_le ν hR hB hF_meas hF_bd)
  calc
    mH = Real.sqrt (mH ^ 2) := (Real.sqrt_sq hmH_nonneg).symm
    _ ≤ Real.sqrt ((R : ℝ)⁻¹ * ∫ ω, (l2UnifNorm B (F ω)) ^ 2 ∂ν) := Real.sqrt_le_sqrt hsq_le
    _ = (Real.sqrt R)⁻¹ * Real.sqrt (∫ ω, (l2UnifNorm B (F ω)) ^ 2 ∂ν) := by
      rw [Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg R)), Real.sqrt_inv]

/-- **One-sided McDiarmid exponential concentration bound** on product probability spaces: for
`0 ≤ t` and a measurable observable `h` with bounded differences `k`,
`(Measure.pi μ).real {ω | t ≤ h ω - ∫ ω', h ω' ∂Measure.pi μ} ≤
  exp (-2 * t ^ 2 / ∑ i, (k i) ^ 2)`. -/
theorem mcdiarmid_sub_integral_ge_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {h : (∀ i, α i) → ℝ} (hh : Measurable h) {k : ι → ℝ}
    (hbd : ProbabilityTheory.HasBoundedDifferences h k) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {ω | t ≤ h ω - ∫ ω', h ω' ∂Measure.pi μ} ≤
      Real.exp (-2 * t ^ 2 / ∑ i, (k i) ^ 2) :=
  hbd.measureReal_sub_integral_ge_le μ hh ht

/-- **Strict one-sided McDiarmid tail bound**: when `0 < ∑ i, (k i) ^ 2` and `ν ∈ (0, 1)`, at
`t = √((1 / 2) * log (1 / ν) * ∑ i, (k i) ^ 2)` the upper tail event `{ω | t ≤ h ω - 𝔼[h]}` has
probability strictly less than `ν`. -/
theorem mcdiarmid_sub_integral_ge_lt {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {h : (∀ i, α i) → ℝ} (hh : Measurable h) {k : ι → ℝ}
    (hbd : ProbabilityTheory.HasBoundedDifferences h k) (hk_pos : 0 < ∑ i, (k i) ^ 2)
    {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    (Measure.pi μ).real
      {ω | Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν) * ∑ i, (k i) ^ 2) ≤
        h ω - ∫ ω', h ω' ∂Measure.pi μ} < ν := by
  set π : Measure (∀ i, α i) := Measure.pi μ
  set S : ℝ := ∑ i, (k i) ^ 2
  have hlog_pos : 0 < Real.log (1 / ν) := Real.log_pos (one_lt_one_div hν.1 hν.2)
  have harg_pos : 0 < (1 / 2 : ℝ) * Real.log (1 / ν) * S := by positivity
  set t : ℝ := Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν) * S)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr harg_pos
  have ht_sq : t ^ 2 = (1 / 2 : ℝ) * Real.log (1 / ν) * S := Real.sq_sqrt harg_pos.le
  set I : ℝ := ∫ ω', h ω' ∂π
  set X : (∀ i, α i) → ℝ := fun ω ↦ h ω - I
  have hX_meas : Measurable X := hh.sub measurable_const
  have hh_int : Integrable h π := hbd.integrable μ hh
  have hX_int : Integrable X π := hh_int.sub (integrable_const I)
  have hX_mean : ∫ ω, X ω ∂π = 0 := by rw [integral_sub hh_int (integrable_const I)]; simp [I]
  set s : ℝ := 4 * t / S
  have hs_pos : 0 < s := div_pos (by positivity) hk_pos
  have hmgf : ∫ ω, Real.exp (s * X ω) ∂π ≤ Real.exp ((s ^ 2 / 8) * S) :=
    hbd.integral_exp_mul_sub_integral_le μ hh s
  have hexp_int : Integrable (fun ω ↦ Real.exp (s * X ω)) π :=
    (hbd.hasSubgaussianMGF_sub_integral μ hh).integrable_exp_mul s
  set A : Set (∀ i, α i) := {ω | t ≤ X ω}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hX_meas
  have hAc_ne : π Aᶜ ≠ 0 := by
    intro hAc
    have hle : (∫ _, t ∂π) ≤ ∫ ω, X ω ∂π :=
      integral_mono_ae (integrable_const t) hX_int (ae_iff.mpr hAc)
    simp only [integral_const, probReal_univ, one_smul, hX_mean] at hle; linarith
  have hAc_real_pos : 0 < π.real Aᶜ :=
    lt_of_le_of_ne measureReal_nonneg
      ((measureReal_ne_zero_iff (measure_ne_top π Aᶜ)).mpr hAc_ne).symm
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  let ω₀ : ∀ i, α i := fun i ↦ Classical.choice (hne i)
  set L : ℝ := -((∑ i, k i) + |h ω₀| + |I|)
  have hX_ge_L : ∀ ω, L ≤ X ω := fun ω ↦
    neg_le_of_abs_le ((abs_sub (h ω) I).trans (add_le_add (hbd.abs_le_sum_add_abs ω₀ ω) le_rfl))
  have hAc_int_pos : 0 < ∫ ω in Aᶜ, Real.exp (s * X ω) ∂π := by
    have hlow : ∫ _ in Aᶜ, Real.exp (s * L) ∂π ≤ ∫ ω in Aᶜ, Real.exp (s * X ω) ∂π :=
      integral_mono (integrable_const (Real.exp (s * L))) hexp_int.integrableOn fun ω ↦
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hX_ge_L ω) hs_pos.le)
    rw [setIntegral_const, smul_eq_mul] at hlow
    exact (mul_pos hAc_real_pos (Real.exp_pos _)).trans_le hlow
  have hA_int_le : π.real A * Real.exp (s * t) ≤ ∫ ω in A, Real.exp (s * X ω) ∂π := by
    rw [show π.real A * Real.exp (s * t) = ∫ _ in A, Real.exp (s * t) ∂π by
      rw [setIntegral_const, smul_eq_mul]]
    exact setIntegral_mono_on (integrable_const _) hexp_int.integrableOn hA_meas fun ω hω ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hs_pos.le)
  have hsplit := integral_add_compl hA_meas hexp_int
  have hstrict : π.real A * Real.exp (s * t) < ∫ ω, Real.exp (s * X ω) ∂π := by linarith
  have hrhs_eq : Real.exp ((s ^ 2 / 8) * S) = ν * Real.exp (s * t) := by
    have hexp_arg : (s ^ 2 / 8) * S = Real.log ν + s * t := by
      have hlog_inv : Real.log (1 / ν) = -Real.log ν := by rw [one_div, Real.log_inv]
      have hS_ne : S ≠ 0 := hk_pos.ne'
      have hs_eq : s = 4 * t / S := rfl
      rw [hs_eq]; field_simp [hS_ne]; rw [ht_sq]
      linarith [mul_comm (Real.log ν) S, mul_comm (Real.log (1 / ν)) S,
        congrArg (· * S) hlog_inv]
    rw [hexp_arg, Real.exp_add, Real.exp_log hν.1]
  exact lt_of_mul_lt_mul_right ((hstrict.trans_le hmgf).trans_eq hrhs_eq) (Real.exp_nonneg _)

/-- **Strict high-probability McDiarmid upper bound**: if `∫ ω', h ω' ∂Measure.pi μ ≤ B_exp` and
`ν ∈ (0, 1)`, then with probability strictly greater than `1 - ν` (covering both degenerate zero
constants and positive bounded-difference sums),
`h ω ≤ B_exp + √((1 / 2) * log (1 / ν) * ∑ i, (k i) ^ 2)`. -/
theorem one_sub_lt_measureReal_le_of_hasBoundedDifferences {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {h : (∀ i, α i) → ℝ} (hh : Measurable h)
    {k : ι → ℝ} (hbd : ProbabilityTheory.HasBoundedDifferences h k)
    {B_exp : ℝ} (hB_exp : ∫ ω', h ω' ∂Measure.pi μ ≤ B_exp)
    {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    1 - ν < (Measure.pi μ).real
      {ω | h ω ≤ B_exp + Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν) * ∑ i, (k i) ^ 2)} := by
  set π : Measure (∀ i, α i) := Measure.pi μ
  set S : ℝ := ∑ i, (k i) ^ 2
  set t : ℝ := Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν) * S)
  by_cases hS : S = 0
  · have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
    let ω₀ : ∀ i, α i := fun i ↦ Classical.choice (hne i)
    have hk0 : ∀ i, k i = 0 := fun i ↦ sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (k j)).mp hS i (Finset.mem_univ i)
    have hconst : ∀ ω, h ω = h ω₀ := fun ω ↦ by
      have hdiff := hbd.abs_sub_le_sum ω ω₀
      simp only [hk0, Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero] at hdiff; exact hdiff
    have hmean_eq : ∫ ω', h ω' ∂π = h ω₀ := by
      rw [show h = fun _ ↦ h ω₀ from funext hconst]; simp
    have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
    have huniv : {ω | h ω ≤ B_exp + t} = Set.univ := by
      ext ω; rw [Set.mem_ofPred_eq]; simp only [Set.mem_univ, iff_true]
      linarith [hconst ω, hmean_eq, hB_exp]
    rw [huniv, probReal_univ]; linarith [hν.1]
  · have hS_pos : 0 < S :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (k i)) (Ne.symm hS)
    set E : Set (∀ i, α i) := {ω | h ω ≤ B_exp + t}
    set A : Set (∀ i, α i) := {ω | t ≤ h ω - ∫ ω', h ω' ∂π}
    have hE_meas : MeasurableSet E := measurableSet_le hh measurable_const
    have hsub : Eᶜ ⊆ A := fun ω hω ↦ by
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      rw [Set.mem_ofPred_eq]; linarith
    have hlt : π.real A < ν := mcdiarmid_sub_integral_ge_lt μ hh hbd hS_pos hν
    have hcompl_le : 1 - π.real E ≤ π.real A := by
      rw [← probReal_compl_eq_one_sub hE_meas]; exact measureReal_mono hsub
    linarith

/-- **Maurey's convex-hull approximation lemma** (equal-weight average form with strict variance
slack `b ^ 2 - ‖fCheck‖ ^ 2 < cBar`): if `∀ f ∈ F, ‖f‖ ≤ b`, `fCheck ∈ closure (convexHull ℝ F)`,
and `0 < N`, there exist `g : Fin N → H` in `F` whose empirical average lies in
`convexHull ℝ (Set.range g)` and satisfies
`‖fCheck - N⁻¹ • ∑ i, g i‖ ^ 2 ≤ cBar / N`. -/
theorem exists_avg_dist_sq_le_of_lt_of_mem_closure_convexHull {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : Set H} {b cBar : ℝ} {fCheck : H} {N : ℕ}
    (hb : ∀ f ∈ F, ‖f‖ ≤ b) (hf : fCheck ∈ closure (convexHull ℝ F))
    (hN : 0 < N) (hc : b ^ 2 - ‖fCheck‖ ^ 2 < cBar) :
    ∃ g : Fin N → H, (∀ i, g i ∈ F) ∧
      (N : ℝ)⁻¹ • (∑ i : Fin N, g i) ∈ convexHull ℝ (Set.range g) ∧
      ‖fCheck - (N : ℝ)⁻¹ • ∑ i : Fin N, g i‖ ^ 2 ≤ cBar / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set ε : ℝ := (cBar - (b ^ 2 - ‖fCheck‖ ^ 2)) / (N : ℝ)
  have hε : 0 < ε := div_pos (sub_pos.mpr hc) hN_pos
  obtain ⟨g, hgF, hsq⟩ :=
    InnerProductSpace.exists_avg_dist_sq_le_add_of_mem_closure_convexHull hb hf hN hε
  have hconv : (N : ℝ)⁻¹ • (∑ i : Fin N, g i) ∈ convexHull ℝ (Set.range g) := by
    rw [mem_convexHull_iff_exists_fintype]
    refine ⟨Fin N, inferInstance, fun _ ↦ (N : ℝ)⁻¹, g,
      fun _ ↦ inv_nonneg.mpr hN_pos.le, ?_, fun i ↦ ⟨i, rfl⟩, (Finset.smul_sum).symm⟩
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN_pos.ne'
  refine ⟨g, hgF, hconv, hsq.trans_eq ?_⟩
  simp only [ε]; field_simp [hN_pos.ne']; ring

/-- **Maurey's convex-hull approximation lemma** (existential convex-combination form): under the
same hypotheses, there exist `N` atoms `g : Fin N → H` in `F` and an element
`fBar ∈ convexHull ℝ (Set.range g)` (hence `fBar ∈ convexHull ℝ F`) such that
`‖fCheck - fBar‖ ^ 2 ≤ cBar / N`. -/
theorem exists_mem_convexHull_norm_sub_sq_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : Set H} {b cBar : ℝ} {fCheck : H} {N : ℕ}
    (hb : ∀ f ∈ F, ‖f‖ ≤ b) (hf : fCheck ∈ closure (convexHull ℝ F))
    (hN : 0 < N) (hc : b ^ 2 - ‖fCheck‖ ^ 2 < cBar) :
    ∃ (g : Fin N → H) (fBar : H), (∀ i, g i ∈ F) ∧
      fBar ∈ convexHull ℝ (Set.range g) ∧ fBar ∈ convexHull ℝ F ∧
      ‖fCheck - fBar‖ ^ 2 ≤ cBar / (N : ℝ) := by
  obtain ⟨g, hgF, hmem_range, hsq⟩ :=
    exists_avg_dist_sq_le_of_lt_of_mem_closure_convexHull hb hf hN hc
  have hsub : Set.range g ⊆ F := by rintro _ ⟨i, rfl⟩; exact hgF i
  exact ⟨g, (N : ℝ)⁻¹ • ∑ i : Fin N, g i, hgF, hmem_range,
    convexHull_mono hsub hmem_range, hsq⟩

/-- **Width-independent `ℓ¹`-coefficient bound for convex combinations of scaled ridge neurons**:
any convex combination `∑ i : Fin N, u i * (α i * σ ⟪γ i, augInput x⟫_ℝ)` with nonnegative weights
`u` summing to `1` and atom scales `|α i| ≤ S` equals `baseApprox σ θ γ` with
`∑ i : Fin N, |θ i| ≤ S` independent of `N`. -/
theorem exists_baseApprox_sum_abs_le_of_convexComb {n N : ℕ} (σ : ℝ → ℝ)
    {u α : Fin N → ℝ} {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))} {S : ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : ∑ i : Fin N, u i = 1)
    (hα : ∀ i, |α i| ≤ S) :
    ∃ θ : Fin N → ℝ, (∑ i : Fin N, |θ i| ≤ S) ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        (∑ i : Fin N, u i * (α i * σ ⟪γ i, augInput x⟫_ℝ)) = baseApprox σ θ γ x := by
  refine ⟨fun i ↦ u i * α i, ?_, fun x ↦ by simp [baseApprox_apply, mul_assoc]⟩
  calc
    ∑ i : Fin N, |u i * α i|
      = ∑ i : Fin N, u i * |α i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hu_nn i)]
    _ ≤ ∑ i : Fin N, u i * S :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hα i) (hu_nn i)
    _ = (∑ i : Fin N, u i) * S := (Finset.sum_mul _ _ S).symm
    _ = S := by rw [hu_sum, one_mul]

end UsefulRelations

end Papers.arxiv_2303_16251
