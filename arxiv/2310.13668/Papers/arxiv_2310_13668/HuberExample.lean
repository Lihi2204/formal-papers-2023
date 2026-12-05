module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v1),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.Transformations
public import Papers.arxiv_2310_13668.TransformationExamples
public import Papers.arxiv_2310_13668.GeneralMetric
public import Papers.arxiv_2310_13668.HadamardMeans
public import Papers.arxiv_2310_13668.HadamardVariance
public import Papers.arxiv_2310_13668.MedianReduction
public import Papers.arxiv_2310_13668.MedianReductionHadamard

/-!
# Huber-Loss Example (`exa:huber`)

Formalization of `exa:huber` and Remark (i) (`rem:exa:huber:convex`) in Section 6.1
(`sec_varineq_hadamard_median.tex`) of Christof Schötz, *Variance Inequalities for Transformed
Fréchet Means in Hadamard Spaces*, `arXiv:2310.13668v1`:

* Exact variance equations in the unique (`z ≤ δ`) and median (`z ≥ δ`) regimes
  (`exa_huber_unique_regime`, `exa_huber_median_regime`).
* Median variance functional (`exa_huber_median_varFunctional`).
* Exact characterizations of `B₀`, Huber-Fréchet mean set, and Fréchet median set
  (`exa_huber_b0_and_means`).
* Application of `thm:varinequ` (`z < δ`), `thm:affinereduction` (`z ≥ δ`), and the convexity
  tail extension from `lmm:closedBoundedConvex` (`exa_huber_varineq_and_convex_extension`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2310_13668

noncomputable section

section HuberExample

/-- Helper: integration formula for symmetric $\pm z$ random variables on $\mathbb{R}$. -/
private lemma symm_pmz_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {z : ℝ} (hz : 0 < z)
    (hp : P.real {ω | Y ω = z} = 1 / 2) (hm : P.real {ω | Y ω = -z} = 1 / 2)
    (f : ℝ → ℝ) :
    Integrable (fun ω ↦ f (Y ω)) P ∧ ∫ ω, f (Y ω) ∂P = (f z + f (-z)) / 2 := by
  let A₁ : Set Ω := {ω | Y ω = z}
  let A₂ : Set Ω := {ω | Y ω = -z}
  have hA₁ : MeasurableSet A₁ := hY (measurableSet_singleton z)
  have hA₂ : MeasurableSet A₂ := hY (measurableSet_singleton (-z))
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.2 fun ω h1 h2 ↦ by
    have : z = -z := h1.symm.trans h2
    linarith
  have hcompl_real : P.real (A₁ ∪ A₂)ᶜ = 0 := by
    have hsum : P.real (A₁ ∪ A₂) = 1 := by
      rw [measureReal_union hdisj hA₂, hp, hm]; norm_num
    rw [measureReal_compl (hA₁.union hA₂), hsum, probReal_univ, sub_self]
  have hae : (fun ω ↦ f (Y ω)) =ᵐ[P]
      (A₁.indicator (fun _ ↦ f z) + A₂.indicator (fun _ ↦ f (-z))) := by
    have h0 : P (A₁ ∪ A₂)ᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top P _)).1 hcompl_real
    filter_upwards [compl_mem_ae_iff.2 h0] with ω hω
    simp only [compl_compl, mem_union, A₁, A₂, mem_ofPred_eq] at hω
    rcases hω with h1 | h2
    · have h2' : ω ∉ A₂ := fun h2 ↦ hdisj.le_bot ⟨h1, h2⟩
      simp [A₁, h1, indicator_of_mem, indicator_of_notMem h2']
    · have h1' : ω ∉ A₁ := fun h1 ↦ hdisj.le_bot ⟨h1, h2⟩
      simp [A₂, h2, indicator_of_mem, indicator_of_notMem h1']
  have hi1 : Integrable (A₁.indicator (fun _ ↦ f z)) P := (integrable_const (f z)).indicator hA₁
  have hi2 : Integrable (A₂.indicator (fun _ ↦ f (-z))) P :=
    (integrable_const (f (-z))).indicator hA₂
  refine ⟨(hi1.add hi2).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  change ∫ ω, A₁.indicator (fun _ ↦ f z) ω + A₂.indicator (fun _ ↦ f (-z)) ω ∂P =
    (f z + f (-z)) / 2
  rw [integral_add hi1 hi2, integral_indicator hA₁, integral_indicator hA₂,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hp, hm]
  ring

private lemma huberLoss_even_eval {δ z q : ℝ} (hz : 0 < z) :
    (huberLoss δ (dist z q) + huberLoss δ (dist (-z) q)) / 2 =
      (huberLoss δ (|q| + z) + huberLoss δ |(|q| - z)|) / 2 := by
  rcases le_total 0 q with hq | hq
  · have h1 : |-z - q| = |q| + z := by
      rw [abs_of_nonneg hq, show -z - q = -(q + z) by ring, abs_neg,
        abs_of_nonneg (by linarith : 0 ≤ q + z)]
    rw [Real.dist_eq, Real.dist_eq, h1, abs_of_nonneg hq, abs_sub_comm z q, add_comm]
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos hq,
      show z - q = -q + z by ring, abs_of_nonneg (by linarith : 0 ≤ -q + z),
      show -z - q = -q - z by ring]

/-- Example `exa:huber`, case $z \le \delta$ (`exa:huber:vareq:unique`): $m = 0$ is a
Huber-Fréchet mean and Fréchet median, and `varFunctional (huberLoss δ) P Y 0 q` is given
explicitly by the three-piece formula in eq. (32). -/
theorem exa_huber_unique_regime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {δ z : ℝ}
    (hδ : 0 < δ) (hz : 0 < z) (hp : P.real {ω | Y ω = z} = 1 / 2)
    (hm : P.real {ω | Y ω = -z} = 1 / 2) (hzd : z ≤ δ) :
    IsTransformedFrechetMean (huberLoss δ) P Y 0 0 ∧
      IsTransformedFrechetMean id P Y 0 0 ∧
      ∀ q : ℝ, varFunctional (huberLoss δ) P Y 0 q =
        if |q| ≤ δ - z then (1 / 2 : ℝ) * q ^ 2
        else if |q| ≤ δ + z then
          (1 / 4 : ℝ) * q ^ 2 + (1 / 2 : ℝ) * (δ - z) * |q| - (1 / 4 : ℝ) * (δ - z) ^ 2
        else δ * |q| - (1 / 2 : ℝ) * (δ ^ 2 + z ^ 2) := by
  have hval (q : ℝ) : varFunctional (huberLoss δ) P Y 0 q =
      (huberLoss δ (|q| + z) + huberLoss δ |(|q| - z)|) / 2 - huberLoss δ z := by
    rw [varFunctional_def,
      (symm_pmz_integral hY hz hp hm (fun y ↦ huberLoss δ (dist y q) - huberLoss δ (dist y 0))).2]
    simp only [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hz]
    have h1 := huberLoss_even_eval (δ := δ) (q := q) hz
    simp only [Real.dist_eq] at h1
    linarith
  have hpiece (q : ℝ) : varFunctional (huberLoss δ) P Y 0 q =
      if |q| ≤ δ - z then (1 / 2 : ℝ) * q ^ 2
      else if |q| ≤ δ + z then
        (1 / 4 : ℝ) * q ^ 2 + (1 / 2 : ℝ) * (δ - z) * |q| - (1 / 4 : ℝ) * (δ - z) ^ 2
      else δ * |q| - (1 / 2 : ℝ) * (δ ^ 2 + z ^ 2) := by
    rw [hval q, huberLoss_le hzd]
    split_ifs with h1 h2
    · have h_add : |q| + z ≤ δ := by linarith
      have h_sub : |(|q| - z)| ≤ δ := abs_le.2 ⟨by linarith [abs_nonneg q], by linarith⟩
      rw [huberLoss_le h_add, huberLoss_le h_sub, sq_abs]; ring_nf; rw [sq_abs]
    · have h_add : δ < |q| + z := by linarith
      have h_sub : |(|q| - z)| ≤ δ := abs_le.2 ⟨by linarith [abs_nonneg q], by linarith⟩
      rw [huberLoss_gt h_add, huberLoss_le h_sub, sq_abs]; ring_nf; rw [sq_abs]; ring
    · have h_add : δ < |q| + z := by linarith
      have h_sub : δ < |(|q| - z)| := by
        rw [abs_of_nonneg (by linarith : 0 ≤ |q| - z)]
        linarith
      rw [huberLoss_gt h_add, huberLoss_gt h_sub, abs_of_nonneg (by linarith : 0 ≤ |q| - z)]
      ring
  have h0_nn : ∀ q : ℝ, 0 ≤ varFunctional (huberLoss δ) P Y 0 q := fun q ↦ by
    rw [hpiece q]
    split_ifs with h1 h2
    · positivity
    · have hlt : δ - z < |q| := lt_of_not_ge h1
      nlinarith [sq_abs q]
    · have hlt : δ + z < |q| := lt_of_not_ge h2
      nlinarith
  have h0_med : IsTransformedFrechetMean id P Y 0 0 := by
    rw [isTransformedFrechetMean_iff]
    refine ⟨fun q ↦ (symm_pmz_integral hY hz hp hm
      (fun y ↦ id (dist y q) - id (dist y 0))).1, fun q ↦ ?_⟩
    simp only [varFunctional_def, id_eq, sub_self, integral_zero]
    rw [(symm_pmz_integral hY hz hp hm (fun y ↦ dist y q - dist y 0)).2]
    simp only [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hz]
    nlinarith [abs_sub_abs_le_abs_sub z q, abs_add_le (z - q) (-z - q),
      le_abs_self (z - q), neg_le_abs (z - q), le_abs_self (-z - q), neg_le_abs (-z - q)]
  refine ⟨?_, h0_med, hpiece⟩
  rw [isTransformedFrechetMean_iff]
  refine ⟨fun q ↦ (symm_pmz_integral hY hz hp hm
    (fun y ↦ huberLoss δ (dist y q) - huberLoss δ (dist y 0))).1, fun q ↦ ?_⟩
  simpa [varFunctional_def] using h0_nn q

/-- Example `exa:huber`, case $z \ge \delta$ (`exa:huber:vareq:median`): explicit three-piece
formula in eq. (33), and $0$ is a Huber-Fréchet mean. -/
theorem exa_huber_median_regime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {δ z : ℝ}
    (hδ : 0 < δ) (hz : 0 < z) (hp : P.real {ω | Y ω = z} = 1 / 2)
    (hm : P.real {ω | Y ω = -z} = 1 / 2) (hdz : δ ≤ z) :
    IsTransformedFrechetMean (huberLoss δ) P Y 0 0 ∧
      ∀ q : ℝ, varFunctional (huberLoss δ) P Y 0 q =
        if |q| ≤ z - δ then 0
        else if |q| ≤ z + δ then
          (1 / 4 : ℝ) * q ^ 2 + (1 / 2 : ℝ) * (δ - z) * |q| + (1 / 4 : ℝ) * (δ - z) ^ 2
        else δ * (|q| - z) := by
  have hval (q : ℝ) : varFunctional (huberLoss δ) P Y 0 q =
      (huberLoss δ (|q| + z) + huberLoss δ |(|q| - z)|) / 2 - huberLoss δ z := by
    rw [varFunctional_def,
      (symm_pmz_integral hY hz hp hm (fun y ↦ huberLoss δ (dist y q) - huberLoss δ (dist y 0))).2]
    simp only [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hz]
    have h1 := huberLoss_even_eval (δ := δ) (q := q) hz
    simp only [Real.dist_eq] at h1
    linarith
  have hτz : huberLoss δ z = δ * (z - (1 / 2 : ℝ) * δ) := by
    rcases hdz.eq_or_lt with rfl | hlt
    · rw [huberLoss_le le_rfl]; ring
    · exact huberLoss_gt hlt
  have hpiece (q : ℝ) : varFunctional (huberLoss δ) P Y 0 q =
      if |q| ≤ z - δ then 0
      else if |q| ≤ z + δ then
        (1 / 4 : ℝ) * q ^ 2 + (1 / 2 : ℝ) * (δ - z) * |q| + (1 / 4 : ℝ) * (δ - z) ^ 2
      else δ * (|q| - z) := by
    have h_add_eval : huberLoss δ (|q| + z) = δ * (|q| + z - (1 / 2 : ℝ) * δ) := by
      rcases (by linarith [abs_nonneg q] : δ ≤ |q| + z).eq_or_lt with h | h
      · rw [huberLoss_le h.symm.le, ← h]; ring
      · exact huberLoss_gt h
    rw [hval q, hτz, h_add_eval]
    split_ifs with h1 h2
    · have hsub : δ ≤ z - |q| := by linarith
      have h_eq : huberLoss δ |(|q| - z)| = δ * (z - |q| - (1 / 2 : ℝ) * δ) := by
        rw [abs_of_nonpos (by linarith [abs_nonneg q] : |q| - z ≤ 0), neg_sub]
        rcases hsub.eq_or_lt with h | h
        · rw [huberLoss_le h.symm.le, ← h]; ring
        · exact huberLoss_gt h
      rw [h_eq]; ring
    · have hsub : |(|q| - z)| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
      rw [huberLoss_le hsub, sq_abs]; ring_nf; rw [sq_abs]; ring
    · have hsub : δ < |(|q| - z)| := by
        rw [abs_of_nonneg (by linarith : 0 ≤ |q| - z)]
        linarith
      rw [huberLoss_gt hsub, abs_of_nonneg (by linarith : 0 ≤ |q| - z)]
      ring
  refine ⟨?_, hpiece⟩
  rw [isTransformedFrechetMean_iff]
  refine ⟨fun q ↦ (symm_pmz_integral hY hz hp hm
    (fun y ↦ huberLoss δ (dist y q) - huberLoss δ (dist y 0))).1, fun q ↦ ?_⟩
  rw [show varFunctional (huberLoss δ) P Y 0 0 = 0 by simp [varFunctional_def], hpiece q]
  split_ifs with h1 h2
  · exact le_rfl
  · have hq : (|q| - (z - δ)) ^ 2 = q ^ 2 + 2 * (δ - z) * |q| + (δ - z) ^ 2 := by
      ring_nf; rw [sq_abs]; ring
    nlinarith [sq_nonneg (|q| - (z - δ))]
  · have hlt : z + δ < |q| := lt_of_not_ge h2
    nlinarith

/-- Example `exa:huber`, median variance functional: $\mathbb{E}[|Y - q| - |Y|]$ equals $0$
for $|q| \le z$ and $|q| - z$ for $|q| \ge z$. -/
theorem exa_huber_median_varFunctional {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {z : ℝ} (hz : 0 < z)
    (hp : P.real {ω | Y ω = z} = 1 / 2) (hm : P.real {ω | Y ω = -z} = 1 / 2) (q : ℝ) :
    varFunctional id P Y 0 q = if |q| ≤ z then 0 else |q| - z := by
  simp only [varFunctional_def, id_eq]
  rw [(symm_pmz_integral hY hz hp hm (fun y ↦ dist y q - dist y 0)).2]
  simp only [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hz]
  rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg hq]
    split_ifs with hqz
    · rw [abs_of_nonneg (by linarith : 0 ≤ z - q),
        show |-z - q| = z + q by
          rw [show -z - q = -(z + q) by ring, abs_neg, abs_of_nonneg (by linarith)]]
      ring
    · have hlt : z < q := lt_of_not_ge hqz
      rw [abs_of_neg (by linarith : z - q < 0), neg_sub,
        show |-z - q| = z + q by
          rw [show -z - q = -(z + q) by ring, abs_neg, abs_of_nonneg (by linarith)]]
      ring
  · rw [abs_of_nonpos hq]
    split_ifs with hqz
    · rw [abs_of_nonneg (by linarith : 0 ≤ z - q),
        show |-z - q| = z + q by
          rw [show -z - q = -(z + q) by ring, abs_neg, abs_of_nonneg (by linarith)]]
      ring
    · have hlt : z < -q := lt_of_not_ge hqz
      rw [abs_of_nonneg (by linarith : 0 ≤ z - q),
        show |-z - q| = -q - z by
          rw [show -z - q = -q - z by ring, abs_of_nonneg (by linarith)]]
      ring

/-- Example `exa:huber`: explicit characterization of `B₀`, the Huber-Fréchet mean set, and the
Fréchet median set `Icc (-z) z`. -/
theorem exa_huber_b0_and_means {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {δ z : ℝ}
    (hδ : 0 < δ) (hz : 0 < z) (hp : P.real {ω | Y ω = z} = 1 / 2)
    (hm : P.real {ω | Y ω = -z} = 1 / 2) (o : ℝ) :
    ({q : ℝ | P.real {ω | ENNReal.ofReal (dist (Y ω) q) < tauFlatThreshold (huberLoss δ)} = 0} =
      if z < δ then {q : ℝ | δ + z ≤ |q|}
      else {q : ℝ | |q| ≤ z - δ ∨ δ + z ≤ |q|}) ∧
    (transformedFrechetMeans (huberLoss δ) P Y o =
      if z ≤ δ then {0} else Icc (δ - z) (z - δ)) ∧
    frechetMedians P Y o = Icc (-z) z := by
  have hthr := tauFlatThreshold_huberLoss hδ
  have hb0_iff (q : ℝ) :
      P.real {ω | ENNReal.ofReal (dist (Y ω) q) < tauFlatThreshold (huberLoss δ)} = 0 ↔
        δ ≤ |z - q| ∧ δ ≤ |-z - q| := by
    let S : Set Ω := {ω | dist (Y ω) q < δ}
    have hS_eq : {ω | ENNReal.ofReal (dist (Y ω) q) < tauFlatThreshold (huberLoss δ)} = S := by
      ext ω; simp [S, hthr, ENNReal.ofReal_lt_ofReal_iff hδ]
    rw [hS_eq]
    have hS_meas : MeasurableSet S :=
      (continuous_id.dist continuous_const).measurable.comp hY measurableSet_Iio
    have hS_ae : S.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun ω ↦
        if dist (Y ω) q < δ then (1 : ℝ) else 0 := ae_of_all P fun ω ↦ by
      simp [S, indicator_apply]
    have hPS : P.real S =
        ((if |z - q| < δ then (1 : ℝ) else 0) + (if |-z - q| < δ then (1 : ℝ) else 0)) / 2 := by
      rw [← mul_one (P.real S), ← smul_eq_mul, ← setIntegral_const (1 : ℝ) (μ := P) (s := S),
        ← integral_indicator hS_meas, integral_congr_ae hS_ae, (symm_pmz_integral hY hz hp hm
        (fun y ↦ if dist y q < δ then (1 : ℝ) else 0)).2]
      simp [Real.dist_eq]
    rw [hPS]
    by_cases h1 : |z - q| < δ <;> by_cases h2 : |-z - q| < δ <;>
      simp [h1, h2, not_le.2, not_lt.1]
  have hb0_eq :
      {q : ℝ | P.real {ω | ENNReal.ofReal (dist (Y ω) q) < tauFlatThreshold (huberLoss δ)} = 0} =
        if z < δ then {q : ℝ | δ + z ≤ |q|} else {q : ℝ | |q| ≤ z - δ ∨ δ + z ≤ |q|} := by
    ext q
    rw [mem_ofPred_eq, hb0_iff q]
    have hmin_ge : (δ ≤ |z - q| ∧ δ ≤ |-z - q|) ↔ δ ≤ |(|q| - z)| := by
      rcases le_total 0 q with hq | hq
      · rw [abs_of_nonneg hq, abs_sub_comm z q]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        rw [show -z - q = -(z + q) by ring, abs_neg, abs_of_nonneg (by linarith)]
        rcases le_or_gt z q with hzq | hqz
        · rw [abs_of_nonneg (by linarith : 0 ≤ q - z)] at h; linarith
        · rw [abs_of_neg (by linarith : q - z < 0)] at h; linarith
      · rw [abs_of_nonpos hq, show |-q - z| = |-z - q| by congr 1; ring]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        rw [abs_of_pos (by linarith : 0 < z - q)]
        rcases le_or_gt (-q) z with hqz | hzq
        · rw [show -z - q = -(z + q) by ring, abs_neg, abs_of_nonneg (by linarith)] at h
          linarith
        · rw [show -z - q = -q - z by ring, abs_of_nonneg (by linarith)] at h
          linarith
    rw [hmin_ge]
    split_ifs with hzd
    · simp only [mem_ofPred_eq]
      constructor
      · intro h
        rcases le_or_gt z |q| with hzq | hqz
        · rw [abs_of_nonneg (by linarith)] at h; linarith
        · rw [abs_of_neg (by linarith)] at h; linarith [abs_nonneg q]
      · intro h
        rw [abs_of_nonneg (by linarith)]; linarith
    · have hdz : δ ≤ z := not_lt.1 hzd
      simp only [mem_ofPred_eq]
      constructor
      · intro h
        rcases le_total z |q| with hzq | hqz
        · right; rw [abs_of_nonneg (by linarith)] at h; linarith
        · left; rw [abs_of_nonpos (by linarith)] at h; linarith
      · rintro (h | h)
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
  have hτ : IsClassS0Plus (huberLoss δ) := huberLoss_mem_isClassS0Plus hδ
  have hint0 : Integrable (fun ω ↦ tauDeriv (huberLoss δ) (dist (Y ω) 0)) P :=
    (symm_pmz_integral hY hz hp hm (fun y ↦ tauDeriv (huberLoss δ) (dist y 0))).1
  have hint_o : Integrable (fun ω ↦ tauDeriv (huberLoss δ) (dist (Y ω) o)) P :=
    (integrable_tauDeriv_iff hY hτ.toIsClassS 0).1 hint0 o
  have hτ_eq_ref : transformedFrechetMeans (huberLoss δ) P Y o =
      transformedFrechetMeans (huberLoss δ) P Y 0 :=
    transformedFrechetMeans_eq_of_ref hY hτ.toIsClassS hint_o
  have hid_eq_ref : frechetMedians P Y o = frechetMedians P Y 0 := by
    ext q
    simp only [mem_frechetMedians_iff, ← mem_transformedFrechetMeans_iff]
    have heq_set : transformedFrechetMeans id P Y o = transformedFrechetMeans id P Y 0 :=
      transformedFrechetMeans_eq_of_ref (P := P) hY isClassS0Plus_id.toIsClassS (by
        have heq : (fun ω ↦ tauDeriv id (dist (Y ω) o)) = fun _ ↦ (1 : ℝ) := by
          ext ω
          rcases eq_or_lt_of_le (dist_nonneg (x := Y ω) (y := o)) with h0 | hpos
          · rw [← h0, tauDeriv_zero]
            have hl : Tendsto (deriv (id : ℝ → ℝ)) (𝓝[>] 0) (𝓝 1) :=
              tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ _ ↦ by simp)
            exact hl.limUnder_eq
          · rw [tauDeriv_of_pos hpos]; simp
        rw [heq]; exact integrable_const 1)
    rw [heq_set]
  have hint_v (q : ℝ) : Integrable (fun ω ↦ huberLoss δ (dist (Y ω) q) -
      huberLoss δ (dist (Y ω) 0)) P :=
    integrable_tau_dist_sub hY hτ.toIsClassS hint0 q 0
  have hint_id (q : ℝ) : Integrable (fun ω ↦ dist (Y ω) q - dist (Y ω) 0) P :=
    integrable_dist_sub hY q 0
  have h0_τ : IsTransformedFrechetMean (huberLoss δ) P Y 0 0 := by
    rcases le_or_gt z δ with hzd | hdz
    · exact (exa_huber_unique_regime hY hδ hz hp hm hzd).1
    · exact (exa_huber_median_regime hY hδ hz hp hm hdz.le).1
  have h0_id : IsTransformedFrechetMean id P Y 0 0 := by
    rw [isTransformedFrechetMean_iff]
    refine ⟨fun q ↦ by simpa only [id_eq] using hint_id q, fun q ↦ ?_⟩
    rw [show varFunctional id P Y 0 0 = 0 by simp [varFunctional_def],
      exa_huber_median_varFunctional hY hz hp hm q]
    split_ifs with hqz
    · exact le_rfl
    · linarith [not_le.1 hqz]
  have hMτ : transformedFrechetMeans (huberLoss δ) P Y o =
      if z ≤ δ then {0} else Icc (δ - z) (z - δ) := by
    rw [hτ_eq_ref]
    ext m
    rw [mem_transformedFrechetMeans_iff, isTransformedFrechetMean_iff]
    have hiff : ((∀ q : ℝ, Integrable (fun ω ↦ huberLoss δ (dist (Y ω) q) -
        huberLoss δ (dist (Y ω) 0)) P) ∧
        ∀ q : ℝ, varFunctional (huberLoss δ) P Y 0 m ≤ varFunctional (huberLoss δ) P Y 0 q) ↔
        varFunctional (huberLoss δ) P Y 0 m ≤ 0 := by
      refine ⟨fun h ↦ by simpa [varFunctional_def] using h.2 0, fun hm0 ↦ ⟨hint_v, fun q ↦ ?_⟩⟩
      exact hm0.trans (by simpa [varFunctional_def] using (isTransformedFrechetMean_iff.1 h0_τ).2 q)
    rw [hiff]
    split_ifs with hzd
    · rw [(exa_huber_unique_regime hY hδ hz hp hm hzd).2.2 m, mem_singleton_iff]
      split_ifs with h1 h2
      · constructor
        · intro hm0; exact sq_eq_zero_iff.1 (by nlinarith)
        · rintro rfl; simp
      · have hlt : δ - z < |m| := lt_of_not_ge h1
        constructor
        · intro hm0; nlinarith [sq_abs m]
        · rintro rfl; simp at hlt; linarith
      · have hlt : δ + z < |m| := lt_of_not_ge h2
        constructor
        · intro hm0; nlinarith
        · rintro rfl; simp at hlt; linarith
    · have hdz : δ ≤ z := (not_le.1 hzd).le
      rw [(exa_huber_median_regime hY hδ hz hp hm hdz).2 m, mem_Icc]
      split_ifs with h1 h2
      · constructor
        · intro _; rw [abs_le] at h1; constructor <;> linarith
        · intro _; exact le_rfl
      · have hlt : z - δ < |m| := lt_of_not_ge h1
        have hpos : 0 < (1 / 4 : ℝ) * m ^ 2 + (1 / 2 : ℝ) * (δ - z) * |m| +
            (1 / 4 : ℝ) * (δ - z) ^ 2 := by
          have heq : (1 / 4 : ℝ) * m ^ 2 + (1 / 2 : ℝ) * (δ - z) * |m| +
              (1 / 4 : ℝ) * (δ - z) ^ 2 = (1 / 4 : ℝ) * (|m| - (z - δ)) ^ 2 := by
            ring_nf; rw [sq_abs]; ring
          rw [heq]
          exact mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.2 hlt))
        constructor
        · intro hm0; linarith
        · intro hm_icc
          exact absurd (abs_le.2 ⟨by linarith [hm_icc.1], by linarith [hm_icc.2]⟩) h1
      · have hlt : z + δ < |m| := lt_of_not_ge h2
        constructor
        · intro hm0; exfalso; nlinarith
        · intro hm_icc
          have habs : |m| ≤ z - δ := abs_le.2 ⟨by linarith [hm_icc.1], by linarith [hm_icc.2]⟩
          linarith
  have hMid : frechetMedians P Y o = Icc (-z) z := by
    rw [hid_eq_ref]
    ext m
    rw [mem_frechetMedians_iff, isTransformedFrechetMean_iff]
    have hiff : ((∀ q : ℝ, Integrable (fun ω ↦ dist (Y ω) q - dist (Y ω) 0) P) ∧
        ∀ q : ℝ, varFunctional id P Y 0 m ≤ varFunctional id P Y 0 q) ↔
        varFunctional id P Y 0 m ≤ 0 := by
      refine ⟨fun h ↦ by simpa [varFunctional_def] using h.2 0, fun hm0 ↦ ⟨hint_id, fun q ↦ ?_⟩⟩
      have h0q : 0 ≤ varFunctional id P Y 0 q := by
        simpa [varFunctional_def] using (isTransformedFrechetMean_iff.1 h0_id).2 q
      exact hm0.trans h0q
    simp only [id_eq]
    rw [hiff, exa_huber_median_varFunctional hY hz hp hm m, mem_Icc, ← abs_le]
    split_ifs with h1
    · exact ⟨fun _ ↦ h1, fun _ ↦ le_rfl⟩
    · constructor
      · intro hm0; exact absurd (sub_pos.2 (not_le.1 h1)) (not_lt_of_ge hm0)
      · intro hle; exact absurd hle h1
  exact ⟨hb0_eq, hMτ, hMid⟩

/-- Example `exa:huber` variance inequalities (`exa:huber:varineq`, `exa:huber:reduc`) and Remark
(i) (`rem:exa:huber:convex`):
- for $z < \delta$, `thm:varinequ` yields `(1/2) * q^2` on `|q| < δ - z`, `(1/4) * q^2` on
  `[δ - z, δ + z)`, and convexity gives `(1/2) * (δ + z) * |q| - (1/4) * (δ + z)^2` on
  `[δ + z, ∞)`;
- for $z \ge \delta$, `thm:affinereduction` yields `δ * (|q| - z)` for `|q| ≥ z` and `0` on
  `[-z, z]`. -/
theorem exa_huber_varineq_and_convex_extension {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {δ z : ℝ}
    (hδ : 0 < δ) (hz : 0 < z) (hp : P.real {ω | Y ω = z} = 1 / 2)
    (hm : P.real {ω | Y ω = -z} = 1 / 2) :
    (z < δ → ∀ q : ℝ,
      (if |q| < δ - z then (1 / 2 : ℝ) * q ^ 2
      else if |q| < δ + z then (1 / 4 : ℝ) * q ^ 2
      else 0) ≤ varFunctional (huberLoss δ) P Y 0 q ∧
      (δ + z ≤ |q| →
        (1 / 2 : ℝ) * (δ + z) * |q| - (1 / 4 : ℝ) * (δ + z) ^ 2 ≤
          varFunctional (huberLoss δ) P Y 0 q)) ∧
    (δ ≤ z → ∀ q : ℝ,
      (if |q| ≤ z then (0 : ℝ) else δ * (|q| - z)) ≤
        varFunctional (huberLoss δ) P Y 0 q) := by
  have hτ : IsClassS0Plus (huberLoss δ) := huberLoss_mem_isClassS0Plus hδ
  have hint0 : Integrable (fun ω ↦ tauDeriv (huberLoss δ) (dist (Y ω) 0)) P :=
    (symm_pmz_integral hY hz hp hm (fun y ↦ tauDeriv (huberLoss δ) (dist y 0))).1
  have h2d_val (x : ℝ) (hx : 0 < x) :
      tauRightSecondDeriv (huberLoss δ) x = if x < δ then 1 else 0 := by
    split_ifs with hlt
    · have hev : tauDeriv (huberLoss δ) =ᶠ[𝓝[>] x] fun u ↦ u := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with u hxu huδ
        rw [tauDeriv_of_pos (hx.trans hxu), (hasDerivAt_huberLoss u (δ := δ)).deriv,
          min_eq_left (le_of_lt huδ)]
      have hx_val : tauDeriv (huberLoss δ) x = x := by
        rw [tauDeriv_of_pos hx, (hasDerivAt_huberLoss x (δ := δ)).deriv, min_eq_left hlt.le]
      have hdr : HasDerivWithinAt (tauDeriv (huberLoss δ)) 1 (Ioi x) x :=
        (hasDerivWithinAt_id x (Ioi x)).congr_of_eventuallyEq hev hx_val
      rw [tauRightSecondDeriv_def]
      exact (hasRightDerivAt_iff.2 hdr).rightDeriv_eq
    · have hge : δ ≤ x := not_lt.1 hlt
      have hev : tauDeriv (huberLoss δ) =ᶠ[𝓝[>] x] fun _ ↦ δ := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        rw [tauDeriv_of_pos (hδ.trans (hge.trans_lt hu)),
          (hasDerivAt_huberLoss u (δ := δ)).deriv, min_eq_right (hge.trans_lt hu).le]
      have hx_val : tauDeriv (huberLoss δ) x = δ := by
        rw [tauDeriv_of_pos hx, (hasDerivAt_huberLoss x (δ := δ)).deriv, min_eq_right hge]
      have hdr : HasDerivWithinAt (tauDeriv (huberLoss δ)) 0 (Ioi x) x :=
        (hasDerivWithinAt_const x (Ioi x) δ).congr_of_eventuallyEq hev hx_val
      rw [tauRightSecondDeriv_def]
      exact (hasRightDerivAt_iff.2 hdr).rightDeriv_eq
  refine ⟨fun hzd q ↦ ?_, fun hdz q ↦ ?_⟩
  · have hm_τ := (exa_huber_unique_regime hY hδ hz hp hm hzd.le).1
    have hvi := varFunctional_ge_half_dist_sq_integral_tauRightSecondDeriv hY hτ hint0 hm_τ q
    rw [Real.dist_eq, sub_zero, sq_abs] at hvi
    have hint_rhs : ∫ ω, tauRightSecondDeriv (huberLoss δ)
        (max (dist (Y ω) 0) (dist (Y ω) q)) ∂P =
        (tauRightSecondDeriv (huberLoss δ) (max (dist z 0) (dist z q)) +
          tauRightSecondDeriv (huberLoss δ) (max (dist (-z) 0) (dist (-z) q))) / 2 :=
      (symm_pmz_integral hY hz hp hm
        (fun y ↦ tauRightSecondDeriv (huberLoss δ) (max (dist y 0) (dist y q)))).2
    rw [hint_rhs] at hvi
    have hpiece : (if |q| < δ - z then (1 / 2 : ℝ) * q ^ 2
        else if |q| < δ + z then (1 / 4 : ℝ) * q ^ 2 else 0) ≤
        varFunctional (huberLoss δ) P Y 0 q := by
      split_ifs with h1 h2
      · have hp_pos : 0 < max (dist z 0) (dist z q) := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hz]; exact lt_max_of_lt_left hz
        have hm_pos : 0 < max (dist (-z) 0) (dist (-z) q) := by
          rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hz]; exact lt_max_of_lt_left hz
        have hp_lt : max (dist z 0) (dist z q) < δ := by
          simp only [Real.dist_eq, sub_zero, abs_of_pos hz]
          exact max_lt hzd (lt_of_le_of_lt (abs_sub_le z 0 q)
            (by rw [sub_zero, zero_sub, abs_neg, abs_of_pos hz]; linarith))
        have hm_lt : max (dist (-z) 0) (dist (-z) q) < δ := by
          simp only [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hz]
          refine max_lt hzd ?_
          rw [show |-z - q| = |z + q| by rw [← abs_neg]; ring_nf]
          exact lt_of_le_of_lt (abs_add_le z q) (by rw [abs_of_pos hz]; linarith)
        rw [h2d_val _ hp_pos, h2d_val _ hm_pos, ite_eq_left hp_lt, ite_eq_left hm_lt] at hvi
        linarith
      · have hp_pos : 0 < max (dist z 0) (dist z q) := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hz]; exact lt_max_of_lt_left hz
        have hm_pos : 0 < max (dist (-z) 0) (dist (-z) q) := by
          rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hz]; exact lt_max_of_lt_left hz
        have hnn1 : 0 ≤ tauRightSecondDeriv (huberLoss δ) (max (dist z 0) (dist z q)) :=
          tauRightSecondDeriv_nonneg hτ.toIsClassS hp_pos
        have hnn2 : 0 ≤ tauRightSecondDeriv (huberLoss δ) (max (dist (-z) 0) (dist (-z) q)) :=
          tauRightSecondDeriv_nonneg hτ.toIsClassS hm_pos
        rcases le_total 0 q with hq | hq
        · have hp_lt : max (dist z 0) (dist z q) < δ := by
            simp only [Real.dist_eq, sub_zero, abs_of_pos hz, abs_of_nonneg hq] at h2 ⊢
            exact max_lt hzd (abs_lt.2 ⟨by linarith, by linarith⟩)
          rw [h2d_val _ hp_pos, ite_eq_left hp_lt] at hvi
          nlinarith [sq_nonneg q]
        · have hm_lt : max (dist (-z) 0) (dist (-z) q) < δ := by
            simp only [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hz, abs_of_nonpos hq] at h2 ⊢
            refine max_lt hzd ?_
            rw [abs_lt]
            constructor <;> linarith
          rw [h2d_val _ hm_pos, ite_eq_left hm_lt] at hvi
          nlinarith [sq_nonneg q]
      · exact (isTransformedFrechetMean_iff.1 hm_τ).2 q |>.trans_eq' (by simp [varFunctional_def])
    refine ⟨hpiece, fun hq_ge ↦ ?_⟩
    have hv := (exa_huber_unique_regime hY hδ hz hp hm hzd.le).2.2 q
    rcases eq_or_lt_of_le hq_ge with hq_eq | hq_gt
    · rw [ite_eq_right (not_le.2 (by linarith : δ - z < |q|)),
        ite_eq_left hq_eq.symm.le] at hv
      rw [hv, ← sq_abs q, ← hq_eq]
      nlinarith
    · rw [ite_eq_right (not_le.2 (by linarith : δ - z < |q|)),
        ite_eq_right (not_le.2 hq_gt)] at hv
      rw [hv]
      have hdiff_dz : 0 ≤ δ - z := by linarith
      nlinarith
  · have hm_τ := (exa_huber_median_regime hY hδ hz hp hm hdz).1
    have hm_b0 :
        P.real {ω | ENNReal.ofReal (dist (Y ω) 0) < tauFlatThreshold (huberLoss δ)} = 0 := by
      rw [tauFlatThreshold_huberLoss hδ]
      have hset : {ω | ENNReal.ofReal (dist (Y ω) 0) < ENNReal.ofReal δ} =
          {ω | dist (Y ω) 0 < δ} := by
        ext ω; simp [ENNReal.ofReal_lt_ofReal_iff hδ]
      rw [hset]
      let A : Set Ω := {ω | Y ω = z} ∪ {ω | Y ω = -z}
      have hA_meas : MeasurableSet A :=
        (hY (measurableSet_singleton z)).union (hY (measurableSet_singleton (-z)))
      have hnull : ({ω | dist (Y ω) 0 < δ} : Set Ω) ⊆ Aᶜ := by
        intro ω hω hmem
        rcases hmem with h1 | h2
        · rw [mem_ofPred_eq] at hω h1
          rw [h1, Real.dist_eq, sub_zero, abs_of_pos hz] at hω; linarith
        · rw [mem_ofPred_eq] at hω h2
          rw [h2, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hz] at hω; linarith
      have hcompl : P.real Aᶜ = 0 := by
        have hdisj : Disjoint {ω | Y ω = z} {ω | Y ω = -z} := Set.disjoint_left.2 fun ω h1 h2 ↦ by
          have : z = -z := h1.symm.trans h2
          linarith
        have h12 : P.real A = 1 := by
          rw [measureReal_union hdisj (hY (measurableSet_singleton (-z))), hp, hm]; norm_num
        rw [measureReal_compl hA_meas, h12, probReal_univ, sub_self]
      have hm_le := measureReal_mono (μ := P) hnull
      linarith [measureReal_nonneg (μ := P) (s := {ω | dist (Y ω) 0 < δ})]
    have hthr_fin : tauFlatThreshold (huberLoss δ) < ⊤ := by
      rw [tauFlatThreshold_huberLoss hδ]; exact ENNReal.ofReal_lt_top
    have hred := (varFunctional_ge_tauDeriv_mul_varFunctional_id_of_mem_b0 hY hτ hthr_fin hm_b0 q).1
    have hx₀_eq : (tauFlatThreshold (huberLoss δ)).toReal = δ := by
      rw [tauFlatThreshold_huberLoss hδ, ENNReal.toReal_ofReal hδ.le]
    have hdδ : tauDeriv (huberLoss δ) δ = δ := by
      rw [tauDeriv_of_pos hδ, (hasDerivAt_huberLoss δ (δ := δ)).deriv, min_self]
    rw [hx₀_eq, hdδ, exa_huber_median_varFunctional hY hz hp hm q] at hred
    simpa [mul_ite, mul_zero] using hred

end HuberExample

end

end Papers.arxiv_2310_13668
