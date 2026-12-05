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
public import Papers.arxiv_2310_13668.GeometryDefs
public import Papers.arxiv_2310_13668.MedianBowtie
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
public import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# Minsker Sphere / Beta-Distribution Lower Bound Example

Formalization of the high-dimensional sphere / Beta-distribution median lower bound example
(`sec_varineq_hadamard_median.tex`, lines 631–696) and the counterexample to the intermediate
bowtie inclusion claimed at lines 648 and 655 of Christof Schötz, *Variance Inequalities for
Transformed Fréchet Means in Hadamard Spaces*, `arXiv:2310.13668v1`.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2310_13668

noncomputable section

private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)

private lemma integrable_dist_sub_const {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q}
    (hY : AEMeasurable Y P) (o q : Q) :
    Integrable (fun ω ↦ dist (Y ω) q - dist (Y ω) o) P :=
  Integrable.of_bound ((by fun_prop : Measurable fun y : Q ↦ dist y q - dist y o).comp_aemeasurable
    hY).aestronglyMeasurable (dist q o) (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, dist_comm _ q, dist_comm _ o]; exact abs_dist_sub_le q o (Y ω))

/-! ### Minsker sphere / Beta example (`lines 631–696`) -/

section MinskerExample

private lemma norm_sq_add_single {k : ℕ} {i j : Fin k} (hij : i ≠ j) (a b : ℝ) :
    ‖a • EuclideanSpace.single i (1 : ℝ) + b • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 =
      a ^ 2 + b ^ 2 := by
  simp [norm_add_sq_real, norm_smul, EuclideanSpace.orthonormal_single.norm_eq_one,
    real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.orthonormal_single.inner_eq_zero hij]

/-- Counterexample witnessing that the intermediate inclusion claimed in
`sec_varineq_hadamard_median.tex` (lines 648 and 655) fails when $\langle y, v\rangle < 0$. -/
theorem minsker_bowtie_subset_counterexample :
    ∃ (q y : EuclideanSpace ℝ (Fin 2)) (η : ℝ),
      q ≠ 0 ∧ ‖q‖ < Real.sqrt 2 ∧ ‖y‖ ^ 2 = 2 ∧ η ∈ Icc 0 1 ∧
        let v := ‖q‖⁻¹ • q
        η ^ 2 * ‖q‖ ^ 2 + ⟪y, v⟫_ℝ ^ 2 ≤ (1 - η ^ 2) * ‖y‖ ^ 2 ∧ y ∉ bowtieComplement 0 q η := by
  let e0 : Euc 2 := EuclideanSpace.single 0 1; let e1 : Euc 2 := EuclideanSpace.single 1 1
  let q : Euc 2 := (7 / 5 : ℝ) • e0
  let y : Euc 2 := (-3 * Real.sqrt 2 / 5) • e0 + (4 * Real.sqrt 2 / 5) • e1
  have hq_n : ‖q‖ = 7 / 5 := by simp [q, e0, norm_smul]
  have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hq_n; norm_num at hq_n
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hy_sq : ‖y‖ ^ 2 = 2 := by
    dsimp [y, e0, e1]; rw [norm_sq_add_single (by decide : (0 : Fin 2) ≠ 1)]; nlinarith
  have hyv : ⟪y, ‖q‖⁻¹ • q⟫_ℝ = -3 * Real.sqrt 2 / 5 := by
    rw [show ‖q‖⁻¹ • q = e0 by dsimp [q]; rw [hq_n, smul_smul]; norm_num, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show ‖e0‖ = 1 by simp [e0],
      show ⟪e1, e0⟫_ℝ = 0 by simp [e0, e1, EuclideanSpace.inner_single_left]]; ring
  have hyq_sq : ‖y - q‖ ^ 2 = (99 + 42 * Real.sqrt 2) / 25 := by
    rw [show y - q = (-3 * Real.sqrt 2 / 5 - 7 / 5) • e0 + (4 * Real.sqrt 2 / 5) • e1 by
      dsimp [y, q]; rw [sub_smul]; abel, norm_sq_add_single (by decide : (0 : Fin 2) ≠ 1)]
    nlinarith
  refine ⟨q, y, 1 / 2, hq_ne, hq_n ▸ Real.lt_sqrt_of_sq_lt (by norm_num), hy_sq,
    ⟨by norm_num, by norm_num⟩, by rw [hyv, hy_sq, hq_n]; nlinarith, ?_⟩
  rw [mem_bowtieComplement_zero_iff_inner hq_ne (by norm_num : (0 : ℝ) < 1 / 2), not_le, hyv, hy_sq,
    hyq_sq]
  nlinarith [Real.sqrt_nonneg 2, le_max_right 2 ((99 + 42 * Real.sqrt 2) / 25)]

/-- Beta tail convergence: $\mathrm{Beta}(1/2, (k - 1)/2)([0, \varepsilon]) \to 1$ as
$k \to \infty$. -/
theorem tendsto_betaMeasure_Iic_one {ε : ℝ} (hε : 0 < ε) : Tendsto (fun k : ℕ ↦
    (betaMeasure (1 / 2 : ℝ) (((k : ℝ) - 1) / 2)).real (Iic ε)) atTop (𝓝 1) := by
  have hg : Tendsto (fun k : ℕ ↦ 1 - 1 / (ε * (k : ℝ))) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv, mul_comm] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := ε⁻¹)).mul (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 2] with k hk
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hβ : 0 < ((k : ℝ) - 1) / 2 := by linarith
    set μ := betaMeasure (1 / 2 : ℝ) (((k : ℝ) - 1) / 2)
    have _ := isProbabilityMeasureBeta (by norm_num : (0 : ℝ) < 1 / 2) hβ
    have hmk := mul_meas_ge_le_integral_of_nonneg
      ((TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _).mono fun _ hx ↦ hx.1.le)
      ((integrable_const (μ := μ) (1 : ℝ)).mono' measurable_id.aestronglyMeasurable
        ((TauCeti.Probability.ae_mem_Icc_betaMeasure _ _).mono fun _ hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)) ε
    rw [TauCeti.Probability.integral_id_betaMeasure (by norm_num : (0 : ℝ) < 1 / 2) hβ] at hmk
    have hm : μ.real {x : ℝ | ε ≤ x} ≤ 1 / (ε * (k : ℝ)) := by
      rw [le_div_iff₀' (mul_pos hε (by linarith))]
      have := mul_le_mul_of_nonneg_left hmk (by linarith : (0 : ℝ) ≤ k)
      rw [show (k : ℝ) * (1 / 2 / (1 / 2 + ((k : ℝ) - 1) / 2)) = 1 by
        field_simp [show (k : ℝ) ≠ 0 by linarith]; ring] at this; linarith
    linarith [probReal_compl_eq_one_sub (μ := μ) (s := Iic ε) measurableSet_Iic,
      measureReal_mono (μ := μ) (show (Iic ε)ᶜ ⊆ {x : ℝ | ε ≤ x} from fun _ hx ↦ le_of_not_ge hx)
        (measure_ne_top μ _)]
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have _ := isProbabilityMeasureBeta (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : 0 < ((k : ℝ) - 1) / 2); exact measureReal_le_one

private lemma isProbabilityMeasure_uniformSphere_fin {k : ℕ} (hk : 2 ≤ k) :
    IsProbabilityMeasure (TauCeti.Probability.uniformSphereMeasure (Euc k)) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩; infer_instance

private lemma two_mul_norm_le_add_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x q : E) : 2 * ‖x‖ ≤ ‖x - q‖ + ‖x + q‖ := by
  have h := norm_add_le (x - q) (x + q); rwa [show (x - q) + (x + q) = (2 : ℝ) • x by module,
    norm_smul, Real.norm_of_nonneg zero_le_two] at h

/-- In the Minsker sphere example ($k \ge 2$), $0$ is a Fréchet median of $Y = \sqrt{k}\, U$. -/
theorem zero_mem_frechetMedians_uniformSphere {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (hk : 2 ≤ k)
    {U : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1}
    (hU : HasLaw U (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))) P) :
    (0 : EuclideanSpace ℝ (Fin k)) ∈
      frechetMedians P (fun ω ↦ Real.sqrt k • (U ω : EuclideanSpace ℝ (Fin k))) 0 := by
  let μ := TauCeti.Probability.uniformSphereMeasure (Euc k)
  have _ := isProbabilityMeasure_uniformSphere_fin hk
  rw [mem_frechetMedians_iff, isTransformedFrechetMean_iff_zero_le fun q ↦ integrable_dist_sub_const
    ((by fun_prop : Measurable fun u : Metric.sphere (0 : Euc k) 1 ↦
      Real.sqrt k • (u : Euc k)).comp_aemeasurable hU.aemeasurable) 0 q]; intro q
  let f (r : Euc k) (u : Metric.sphere (0 : Euc k) 1) : ℝ :=
    ‖Real.sqrt k • (u : Euc k) - r‖ - ‖Real.sqrt k • (u : Euc k)‖
  have hf r : Continuous (f r) := by fun_prop
  have hint_bd r : Integrable (f r) μ := Integrable.of_bound (hf r).aestronglyMeasurable ‖r‖
    (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).le.trans
      ((abs_norm_sub_norm_le _ _).trans_eq (by simp)))
  have hvar : varFunctional id P (fun ω ↦ Real.sqrt k • (U ω : Euc k)) 0 q = ∫ u, f q u ∂μ := by
    rw [varFunctional_def]
    simpa [id_eq, dist_eq_norm, f] using hU.integral_comp (hf q).aestronglyMeasurable
  have hneg : ∫ u, f q u ∂μ = ∫ u, f (-q) u ∂μ := by
    dsimp only [μ]; conv_lhs => rw [← (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure]
    rw [integral_map (by fun_prop) (hf q).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      change ‖Real.sqrt k • -(u : Euc k) - q‖ - ‖Real.sqrt k • -(u : Euc k)‖ = f (-q) u
      rw [show Real.sqrt k • -(u : Euc k) - q = -(Real.sqrt k • (u : Euc k) - (-q)) by
        rw [smul_neg, sub_neg_eq_add]; abel, smul_neg, norm_neg, norm_neg])
  have hsum : 0 ≤ ∫ u, (f (-q) u + f q u) ∂μ := integral_nonneg fun u ↦ by
    dsimp [f]; rw [sub_neg_eq_add]
    linarith [two_mul_norm_le_add_symm (Real.sqrt k • (u : Euc k)) q]
  rw [integral_add (hint_bd (-q)) (hint_bd q), ← hneg, ← hvar] at hsum; linarith

/-- Minsker sphere example: explicit nonasymptotic Beta lower bound. -/
theorem minsker_sphere_varFunctional_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (hk : 2 ≤ k)
    {U : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1}
    (hU : HasLaw U (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))) P)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (q : EuclideanSpace ℝ (Fin k))
    (hq : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (Real.sqrt k) \ {0}) :
    let η := Real.sqrt ((1 - δ) / (2 * (1 + Real.sqrt δ)))
    let Y := fun ω ↦ Real.sqrt k • (U ω : EuclideanSpace ℝ (Fin k))
    (1 / 4 : ℝ) * η ^ 2 * ‖q‖ ^ 2 * (k : ℝ) ^ (-(1 / 2 : ℝ)) *
        (betaMeasure (1 / 2 : ℝ) (((k : ℝ) - 1) / 2)).real (Iic δ) ≤ varFunctional id P Y 0 q := by
  dsimp only; set η : ℝ := Real.sqrt ((1 - δ) / (2 * (1 + Real.sqrt δ)))
  let Y : Ω → Euc k := fun ω ↦ Real.sqrt k • (U ω : Euc k); have hk_p : (0 : ℝ) < k := by positivity
  have hY_ae : AEMeasurable Y P := (by fun_prop : Measurable fun u : Metric.sphere (0 : Euc k) 1 ↦
    Real.sqrt k • (u : Euc k)).comp_aemeasurable hU.aemeasurable
  have hq_ne : q ≠ 0 := hq.2; have hq_lt : ‖q‖ < Real.sqrt k := by simpa using hq.1
  set v : Euc k := ‖q‖⁻¹ • q; have hv_n : ‖v‖ = 1 := norm_smul_inv_norm hq_ne
  have hη_sq : η ^ 2 = (1 - δ) / (2 * (1 + Real.sqrt δ)) :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.2 hδ.2.le) (by positivity))
  have hU_sq : HasLaw (fun ω ↦ ⟪(U ω : Euc k), v⟫_ℝ ^ 2)
      (betaMeasure (1 / 2 : ℝ) (((k : ℝ) - 1) / 2)) P := by
    have hs := hU.sq_inner_uniformSphereMeasure (by simpa [finrank_euclideanSpace_fin] using hk) v
    rw [finrank_euclideanSpace_fin, hv_n, one_pow] at hs
    simpa [show (fun ω ↦ ⟪v, (U ω : Euc k)⟫_ℝ ^ 2) = fun ω ↦ ⟪(U ω : Euc k), v⟫_ℝ ^ 2 from
      funext fun _ ↦ by rw [real_inner_comm], one_mul, Measure.map_id] using hs
  have hset := varFunctional_id_ge_of_set hY_ae (zero_mem_frechetMedians_uniformSphere hk hU)
    hq_ne (hU_sq.aemeasurable.nullMeasurable measurableSet_Iic)
    (S := {ω | ⟪(U ω : Euc k), v⟫_ℝ ^ 2 ≤ δ}) (M := 2 * Real.sqrt k) (η := η) fun ω hω ↦ by
      have hy_n : ‖Y ω‖ = Real.sqrt k := by simp [Y, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mem_sphere_zero_iff_norm.1 (U ω).2]
      have hy_sq : ‖Y ω‖ ^ 2 = k := by rw [hy_n, Real.sq_sqrt hk_p.le]
      have hy_in : |⟪Y ω, v⟫_ℝ| ≤ Real.sqrt δ * Real.sqrt k := by
        rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, Real.sq_sqrt hδ.1.le,
          Real.sq_sqrt hk_p.le]; dsimp [Y]; rw [real_inner_smul_left, mul_pow, Real.sq_sqrt hk_p.le]
        exact (mul_le_mul_of_nonneg_left (hω : _ ≤ δ) hk_p.le).trans_eq (mul_comm _ _)
      have hyq_sq : ‖Y ω - q‖ ^ 2 ≤ 2 * (1 + Real.sqrt δ) * k := by
        have hq_eq : q = ‖q‖ • v := by
          dsimp [v]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hq_ne), one_smul]
        have hcross : ‖q‖ * (-⟪Y ω, v⟫_ℝ) ≤ Real.sqrt δ * k :=
          (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hy_in) (norm_nonneg q)).trans
            ((mul_le_mul_of_nonneg_right hq_lt.le (by positivity)).trans_eq
              (by rw [mul_left_comm, Real.mul_self_sqrt hk_p.le]))
        rw [norm_sub_sq_real, show ⟪Y ω, q⟫_ℝ = ‖q‖ * ⟪Y ω, v⟫_ℝ by
          nth_rw 1 [hq_eq, real_inner_smul_right]]
        nlinarith [hq_lt, norm_nonneg q, Real.sq_sqrt hk_p.le]
      refine ⟨?_, ?_⟩
      · rw [mem_bowtieComplement_zero_iff_inner hq_ne
          (Real.sqrt_pos.2 (div_pos (sub_pos.2 hδ.2) (by positivity)))]
        have h_in : ⟪Y ω, v⟫_ℝ ^ 2 ≤ δ * k := by
          nlinarith [sq_abs ⟪Y ω, v⟫_ℝ, abs_nonneg ⟪Y ω, v⟫_ℝ,
            Real.sq_sqrt hδ.1.le, Real.sq_sqrt hk_p.le]
        have hm : η ^ 2 * max (‖Y ω‖ ^ 2) (‖Y ω - q‖ ^ 2) ≤ (1 - δ) * k := by
          have h1 := mul_le_mul_of_nonneg_left (max_le (by nlinarith [Real.sqrt_nonneg δ]) hyq_sq :
            max (‖Y ω‖ ^ 2) (‖Y ω - q‖ ^ 2) ≤ 2 * (1 + Real.sqrt δ) * k) (sq_nonneg η)
          have h2 : η ^ 2 * (2 * (1 + Real.sqrt δ) * k) = (1 - δ) * k := by
            rw [hη_sq]; field_simp [show 1 + Real.sqrt δ ≠ 0 by positivity]
          linarith
        linarith
      · rw [dist_zero_right, dist_eq_norm, hy_n]
        exact max_le (by linarith [Real.sqrt_nonneg k]) ((norm_sub_le (Y ω) q).trans (by linarith))
  rw [dist_zero_right, hU_sq.measureReal_eq measurableSet_Iic,
    show (2 * Real.sqrt k)⁻¹ = (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hk_p.le, mul_inv, one_div],
    show {x : ℝ | x ≤ δ} = Iic δ from rfl] at hset
  exact hset.trans_eq' (by ring)

/-- Minsker sphere example (`eq:exa:lowerepsi`), uniform $\varepsilon$-threshold form. -/
theorem minsker_sphere_eventually_ge {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ (k : ℕ), K ≤ k →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {U : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1},
        HasLaw U (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))) P →
        ∀ q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (Real.sqrt k) \ {0},
          (1 / 8 : ℝ) * (1 - ε) ≤
            varFunctional id P (fun ω ↦ Real.sqrt k • (U ω : EuclideanSpace ℝ (Fin k))) 0 q /
              (‖q‖ ^ 2 * (k : ℝ) ^ (-(1 / 2 : ℝ))) := by
  set ε' := ε / 2; set δ := ε' ^ 2
  have hε' : ε' ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hε.1, by dsimp [ε']; linarith [hε.2]⟩
  have hδ : δ ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hε'.1, by dsimp [δ]; nlinarith [hε'.1, hε'.2]⟩
  have hη : (Real.sqrt ((1 - δ) / (2 * (1 + Real.sqrt δ)))) ^ 2 = (1 - ε') / 2 := by
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.2 hδ.2.le) (by positivity)), Real.sqrt_sq hε'.1.le]
    dsimp [δ]; field_simp [show 1 + ε' ≠ 0 by linarith [hε'.1]]; ring
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 ((tendsto_betaMeasure_Iic_one hδ.1).eventually
    (le_mem_nhds ((div_lt_one (by linarith [hε'.2])).2 (by dsimp [ε']; linarith [hε.1]) :
      (1 - ε) / (1 - ε') < 1)))
  refine ⟨max 2 K₀, le_max_left _ _, fun k hk Ω _ P _ U hU q hq ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_left 2 K₀).trans hk; have hk_p : (0 : ℝ) < k := by positivity
  have hvi := minsker_sphere_varFunctional_ge hk2 hU hδ q hq; dsimp only at hvi; rw [hη] at hvi
  have hden : 0 < ‖q‖ ^ 2 * (k : ℝ) ^ (-(1 / 2 : ℝ)) :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.2 hq.2)) (Real.rpow_pos_of_pos hk_p _)
  have hm := mul_le_mul_of_nonneg_left (hK₀ k ((le_max_right 2 K₀).trans hk))
    (by linarith [hε'.2] : 0 ≤ (1 / 4 : ℝ) * ((1 - ε') / 2))
  have heq : (1 / 4 : ℝ) * ((1 - ε') / 2) * ((1 - ε) / (1 - ε')) = (1 / 8 : ℝ) * (1 - ε) := by
    field_simp [show 1 - ε' ≠ 0 by linarith [hε'.2]]; ring
  rw [le_div_iff₀ hden]
  exact ((mul_le_mul_of_nonneg_right (hm.trans_eq' heq) hden.le).trans_eq (by ring)).trans hvi

/-- Minsker sphere example (`eq:exa:lowerepsi`), canonical `Filter.liminf` form. -/
theorem minsker_sphere_liminf_ge :
    (1 / 8 : ℝ) ≤ Filter.liminf (fun k : ℕ ↦
      sInf ((fun q : EuclideanSpace ℝ (Fin k) ↦
        varFunctional id (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k)))
          (fun u ↦ Real.sqrt k • (u : EuclideanSpace ℝ (Fin k))) 0 q /
          (‖q‖ ^ 2 * (k : ℝ) ^ (-(1 / 2 : ℝ)))) ''
        (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (Real.sqrt k) \ {0}))) atTop := by
  let S_fun (k : ℕ) : Set ℝ := (fun q : Euc k ↦
    varFunctional id (TauCeti.Probability.uniformSphereMeasure (Euc k))
      (fun u ↦ Real.sqrt k • (u : Euc k)) 0 q / (‖q‖ ^ 2 * (k : ℝ) ^ (-(1 / 2 : ℝ)))) ''
    (Metric.ball (0 : Euc k) (Real.sqrt k) \ {0})
  have hq₀ (k : ℕ) (hk : 2 ≤ k) :
      let q₀ : Euc k := (Real.sqrt k / 2 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ 1
      ‖q₀‖ = Real.sqrt k / 2 ∧ q₀ ∈ Metric.ball (0 : Euc k) (Real.sqrt k) \ {0} := by
    have hk_p : (0 : ℝ) < k := by positivity
    have hn : ‖(Real.sqrt k / 2 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin k) (1 : ℝ)‖ =
        Real.sqrt k / 2 := by
      simp [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) zero_le_two)]
    exact ⟨hn, ⟨by rw [Metric.mem_ball, dist_zero_right, hn]; linarith [Real.sqrt_pos.2 hk_p],
      fun h ↦ by rw [h, norm_zero] at hn; linarith [Real.sqrt_pos.2 hk_p]⟩⟩
  have hcobdd : atTop.IsCoboundedUnder (· ≥ ·) (fun k ↦ sInf (S_fun k)) :=
    Filter.isCoboundedUnder_ge_of_eventually_le atTop (x := (2 : ℝ)) (by
      filter_upwards [eventually_ge_atTop 2] with k hk
      have _ := isProbabilityMeasure_uniformSphere_fin hk; have hk_p : (0 : ℝ) < k := by positivity
      let q₀ : Euc k := (Real.sqrt k / 2 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ 1
      obtain ⟨hq₀_n, hq₀_m⟩ := hq₀ k hk
      have hmem := isTransformedFrechetMean_iff.1
        (mem_frechetMedians_iff.1 (zero_mem_frechetMedians_uniformSphere hk HasLaw.id))
      have hbdd : BddBelow (S_fun k) := ⟨0, by
        rintro _ ⟨q, _, rfl⟩
        have h0 := hmem.2 q; simp only [varFunctional_def, id_eq, sub_self, integral_zero] at h0
        exact div_nonneg (by simpa [varFunctional_def] using h0) (by positivity)⟩
      have hvar_le : varFunctional id (TauCeti.Probability.uniformSphereMeasure (Euc k))
          (fun u ↦ Real.sqrt k • (u : Euc k)) 0 q₀ ≤ ‖q₀‖ := by
        rw [varFunctional_def]
        exact (integral_mono (hmem.1 q₀) (integrable_const ‖q₀‖) fun u ↦ by
          have h1 := dist_triangle (Real.sqrt k • (u : Euc k)) 0 q₀
          rw [dist_zero_left] at h1
          simpa only [id_eq] using sub_le_iff_le_add'.2 h1).trans_eq (by simp)
      refine (csInf_le hbdd ⟨q₀, hq₀_m, rfl⟩).trans ((div_le_div_of_nonneg_right hvar_le
        (by positivity)).trans_eq ?_)
      rw [hq₀_n, Real.rpow_neg hk_p.le, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.2 hk_p).ne'])
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; set δ := min (1 / 2 : ℝ) (4 * ε)
  obtain ⟨K, -, hK⟩ := minsker_sphere_eventually_ge (ε := δ)
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hlim : (1 / 8 : ℝ) * (1 - δ) ≤ Filter.liminf (fun k ↦ sInf (S_fun k)) atTop :=
    le_liminf_of_le hcobdd (by
      filter_upwards [eventually_ge_atTop (max 2 K)] with k hk
      have hk2 : 2 ≤ k := (le_max_left 2 K).trans hk
      have _ := isProbabilityMeasure_uniformSphere_fin hk2
      refine le_csInf ⟨_, _, (hq₀ k hk2).2, rfl⟩ ?_
      rintro _ ⟨q, hq, rfl⟩; exact hK k ((le_max_right 2 K).trans hk) HasLaw.id q hq)
  linarith [min_le_right (1 / 2 : ℝ) (4 * ε)]

end MinskerExample

end

end Papers.arxiv_2310_13668
