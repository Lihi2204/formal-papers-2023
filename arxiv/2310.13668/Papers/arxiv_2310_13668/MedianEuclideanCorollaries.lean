module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v4),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.GeometryDefs
public import Papers.arxiv_2310_13668.HadamardMeans
public import Papers.arxiv_2310_13668.MedianBowtie
public import TauCeti.Probability.Density
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import Papers.arxiv_2310_13668.HadamardGrowth
import Papers.arxiv_2310_13668.TransformationExamples

/-!
# Euclidean Density Variance Inequalities for Fréchet Medians

Formalization of `cor:varinequ:median` (with counterexample and repaired statement for case (i))
and the ball-probability remark in Section 6.3 (`sec_varineq_hadamard_median.tex`) of Christof
Schötz, *Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*,
`arXiv:2310.13668v4`.

## Formalization Notes

- In `sec_varineq_hadamard_median.tex` `\label{cor:varinequ:median}` (i) (lines 727–732, 740–744),
  the bound $c \, d(q, m)^2$ omits a factor $\delta^{k-1}$ from the bowtie density calculation,
  and continuity together with $\rho(m + x) \ge c$ on $\|x\| = \delta$ alone does not rule out
  non-unique medians or arbitrarily small variance increments
  (`cor_varinequ_median_case_i_counterexample`, repaired in `cor_varinequ_median_case_i_repaired`).
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2310_13668

noncomputable section

private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)

private lemma right_left_deriv_eq_of_eqOn {f g : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (h : EqOn f g (Icc 0 L)) : rightDeriv f 0 = rightDeriv g 0 ∧ leftDeriv f L = leftDeriv g L := by
  rw [rightDeriv_def, rightDeriv_def, leftDeriv_def, leftDeriv_def]
  exact ⟨Filter.EventuallyEq.derivWithin_eq (eventually_of_mem (Icc_mem_nhdsGT hL) h)
    (h (left_mem_Icc.2 hL.le)), Filter.EventuallyEq.derivWithin_eq
    (eventually_of_mem (Icc_mem_nhdsLT hL) h) (h (right_mem_Icc.2 hL.le))⟩

private lemma integrable_dist_sub_const {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q}
    (hY : AEMeasurable Y P) (o q : Q) :
    Integrable (fun ω ↦ dist (Y ω) q - dist (Y ω) o) P :=
  Integrable.of_bound ((by fun_prop : Measurable fun y : Q ↦ dist y q - dist y o).comp_aemeasurable
    hY).aestronglyMeasurable (dist q o) (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, dist_comm _ q, dist_comm _ o]; exact abs_dist_sub_le q o (Y ω))

private lemma norm_sq_add_single {k : ℕ} {i j : Fin k} (hij : i ≠ j) (a b : ℝ) :
    ‖a • EuclideanSpace.single i (1 : ℝ) + b • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 =
      a ^ 2 + b ^ 2 := by
  simp [norm_add_sq_real, norm_smul, EuclideanSpace.orthonormal_single.norm_eq_one,
    real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.orthonormal_single.inner_eq_zero hij]

private lemma two_mul_norm_le_add_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x q : E) : 2 * ‖x‖ ≤ ‖x - q‖ + ‖x + q‖ := by
  have h := norm_add_le (x - q) (x + q); rwa [show (x - q) + (x + q) = (2 : ℝ) • x by module,
    norm_smul, Real.norm_of_nonneg zero_le_two] at h

/-! ### Euclidean density variance inequalities (`cor:varinequ:median`) and Remark (i) -/

section EuclideanMedianCorollaries

private lemma mem_bowtieComplement_iff_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m q y : H} (hqm : q ≠ m) {η : ℝ} (hη : 0 < η) :
    y ∈ bowtieComplement m q η ↔ η ^ 2 * max (‖y - m‖ ^ 2) (‖y - q‖ ^ 2) ≤
      ‖y - m‖ ^ 2 - ⟪y - m, ‖q - m‖⁻¹ • (q - m)⟫_ℝ ^ 2 := by
  have hL := dist_pos.2 hqm.symm
  have hd : dist m q = dist (0 : H) (q - m) := by simp [dist_eq_norm]
  have hseg : TauCeti.IsGeodesicSegment (fun u ↦ m + TauCeti.catZeroGeodesic (0 : H) (q - m) u)
      m q := ⟨by simp, by simp, fun u₁ hu₁ u₂ hu₂ ↦ by
    rw [dist_add_left, (TauCeti.isGeodesicSegment_catZeroGeodesic _ _).dist_eq u₁ hu₁ u₂ hu₂, hd]⟩
  obtain ⟨hr, hl⟩ := right_left_deriv_eq_of_eqOn hL
    (f := fun t ↦ dist y (catZeroUnitGeodesic m q t))
    (g := fun t ↦ dist (y - m) (catZeroUnitGeodesic 0 (q - m) t)) fun t ht ↦ by
      dsimp only; have hgeod : catZeroUnitGeodesic m q t = m + catZeroUnitGeodesic 0 (q - m) t := by
        rw [catZeroUnitGeodesic_def, catZeroUnitGeodesic_def, ← hd,
          ← hseg.eq_catZeroGeodesic ⟨div_nonneg ht.1 hL.le, (div_le_one hL).2 ht.2⟩]
      rw [hgeod, dist_eq_norm, dist_eq_norm, sub_add_eq_sub_sub]
  rw [mem_bowtieComplement_iff, dist_comm q m, hr, hl,
    ← show dist (q - m) 0 = dist m q by simp [dist_eq_norm, norm_sub_rev],
    ← mem_bowtieComplement_iff, mem_bowtieComplement_zero_iff_inner (sub_ne_zero.2 hqm) hη,
    sub_sub_sub_cancel_right]

private lemma probReal_preimage_ge_of_density_lb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Y : Ω → Euc k} {ρ : Euc k → ℝ}
    (hY : HasLaw Y (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) P)
    {T : Set (Euc k)} (hT : MeasurableSet T) (φ : Euc k ≃ₗᵢ[ℝ] Euc k) (m : Euc k)
    {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) (hρ : ∀ x, r⁻¹ • φ x ∈ T → b ≤ ρ (m + x)) :
    b * r ^ k * (volume T).toReal ≤ P.real {ω | r⁻¹ • φ (Y ω - m) ∈ T} := by
  let S : Set (Euc k) := {x | r⁻¹ • φ (x - m) ∈ T}
  have hS : MeasurableSet S := hT.preimage ((continuous_const_smul r⁻¹).comp
    (φ.continuous.comp (continuous_id.sub continuous_const))).measurable
  have hrT : MeasurableSet (r • T) := (show r • T = (fun x : Euc k ↦ r⁻¹ • x) ⁻¹' T by
    ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']) ▸
      hT.preimage (continuous_const_smul r⁻¹).measurable
  have hS_vol : (volume S).toReal = r ^ k * (volume T).toReal := by
    rw [show S = (fun x ↦ x + (-m)) ⁻¹' (φ ⁻¹' (r • T)) by
      ext x; simp [S, sub_eq_add_neg, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne'],
      measure_preimage_add_right, φ.measurePreserving.measure_preimage hrT.nullMeasurableSet,
      Measure.addHaar_smul_of_nonneg (volume : Measure (Euc k)) hr.le T,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have htop : (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) S ≠ ⊤ := by
    rw [← hY.map_eq, Measure.map_apply_of_aemeasurable hY.aemeasurable hS]; exact measure_ne_top P _
  have hle := ENNReal.toReal_mono htop (show ENNReal.ofReal b * volume S ≤
      (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) S by
    rw [withDensity_apply _ hS, ← setLIntegral_const]
    exact setLIntegral_mono' hS fun x hx ↦
      ENNReal.ofReal_le_ofReal (by simpa [add_sub_cancel] using hρ (x - m) hx))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb, hS_vol] at hle
  rw [hY.measureReal_eq (p := fun x ↦ r⁻¹ • φ (x - m) ∈ T) hS]
  change _ ≤ (volume.withDensity _ S).toReal; linarith

private lemma varFunctional_id_ge_of_coord0_template {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) {Y : Ω → Euc k} {ρ : Euc k → ℝ}
    (hY : HasLaw Y (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) P)
    {o m q : Euc k} (hm : m ∈ frechetMedians P Y o) (hqm : q ≠ m)
    {T : Set (Euc k)} (hT : MeasurableSet T) {η s M b : ℝ} (hs : 0 < s) (hη : 0 < η)
    (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hdom : ∀ x u : Euc k, u ∈ T → ‖x‖ = s * ‖u‖ → ⟪x, ‖q - m‖⁻¹ • (q - m)⟫_ℝ = s * u ⟨0, hk⟩ →
      η ^ 2 * max (‖x‖ ^ 2) (‖m + x - q‖ ^ 2) ≤ ‖x‖ ^ 2 - ⟪x, ‖q - m‖⁻¹ • (q - m)⟫_ℝ ^ 2 ∧
        max (dist (m + x) m) (dist (m + x) q) ≤ M ∧ b ≤ ρ (m + x)) :
    (1 / 2 : ℝ) * η ^ 2 * ‖q - m‖ ^ 2 * M⁻¹ * (b * s ^ k * (volume T).toReal) ≤
      varFunctional id P Y m q := by
  set v : Euc k := ‖q - m‖⁻¹ • (q - m); have hv : ‖v‖ = 1 := norm_smul_inv_norm (sub_ne_zero.2 hqm)
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k))
  obtain ⟨f, hf⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval v (e.symm ⟨0, hk⟩)
  let φ : Euc k ≃ₗᵢ[ℝ] Euc k := f.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e)
  have hS : NullMeasurableSet ((fun ω ↦ s⁻¹ • φ (Y ω - m)) ⁻¹' T) P :=
    (((continuous_const_smul s⁻¹).comp (φ.continuous.comp
      (continuous_id.sub continuous_const))).measurable.comp_aemeasurable
      hY.aemeasurable).nullMeasurable hT
  have hcheck (x : Euc k) (hx : s⁻¹ • φ x ∈ T) : m + x ∈ bowtieComplement m q η ∧
      max (dist (m + x) m) (dist (m + x) q) ≤ M ∧ b ≤ ρ (m + x) := by
    have hxn : ‖x‖ = s * ‖s⁻¹ • φ x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), φ.norm_map]; field_simp [hs.ne']
    have hxi : ⟪x, v⟫_ℝ = s * (s⁻¹ • φ x) ⟨0, hk⟩ := by
      rw [real_inner_comm, hf x, hv, one_mul]; simp [φ, LinearIsometryEquiv.piLpCongrLeft_apply,
        Equiv.piCongrLeft', PiLp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hs.ne']
    obtain ⟨hbow, hmx, hρx⟩ := hdom x (s⁻¹ • φ x) hx hxn hxi
    exact ⟨(mem_bowtieComplement_iff_sub hqm hη).2 (by simpa using hbow), hmx, hρx⟩
  have hset := varFunctional_id_ge_of_set hY.aemeasurable hm hqm hS (M := M) (η := η) fun ω hω ↦
    by obtain ⟨h1, h2, -⟩ := hcheck (Y ω - m) hω; rw [add_sub_cancel] at h1 h2; exact ⟨h1, h2⟩
  rw [dist_eq_norm] at hset
  exact (mul_le_mul_of_nonneg_left (probReal_preimage_ge_of_density_lb hY hT φ m hs hb
    fun x hx ↦ (hcheck x hx).2.2) (by positivity)).trans hset

private lemma max_dist_le_two_mul {E : Type*} [NormedAddCommGroup E] (m q x : E) {r : ℝ}
    (hr : 0 ≤ r) (hx : ‖x‖ ≤ r) (hq : ‖q - m‖ ≤ r) :
    max (dist (m + x) m) (dist (m + x) q) ≤ 2 * r := by
  rw [dist_eq_norm, add_sub_cancel_left, dist_eq_norm, show m + x - q = x - (q - m) by abel]
  exact max_le (by linarith) ((norm_sub_le x (q - m)).trans (by linarith))

private lemma unique_frechetMedian_of_ball_rpow_bound {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} {Y : Ω → E} {o m : E}
    (hm : m ∈ frechetMedians P Y o) {δ C p : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hbd : ∀ q ∈ Metric.ball m δ, C * ‖q - m‖ ^ p ≤ varFunctional id P Y m q) :
    ∀ m' ∈ frechetMedians P Y o, m' = m := by
  intro m' hm'; by_contra hne; have hm_n := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set t := min (1 / 2 : ℝ) (δ / (2 * ‖m' - m‖))
  have ht_p : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  set q : E := (1 - t) • m + t • m'; have hqm_eq : q - m = t • (m' - m) := by dsimp [q]; module
  have hq_b : q ∈ Metric.ball m δ := by
    rw [Metric.mem_ball, dist_eq_norm, hqm_eq, norm_smul, Real.norm_of_nonneg ht_p.le]
    have htm := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (δ / (2 * ‖m' - m‖)))
      (norm_nonneg (m' - m))
    rw [show δ / (2 * ‖m' - m‖) * ‖m' - m‖ = δ / 2 by field_simp [hm_n.ne']] at htm; linarith
  have hq_ne : q ≠ m := fun h ↦ by
    rw [h, sub_self, eq_comm, smul_eq_zero] at hqm_eq
    exact hqm_eq.elim ht_p.ne' (sub_ne_zero.2 hne)
  have hpos_v : 0 < varFunctional id P Y m q := (mul_pos hC (Real.rpow_pos_of_pos
    (norm_pos_iff.2 (sub_ne_zero.2 hq_ne)) p)).trans_le (hbd q hq_b)
  have hint := (isTransformedFrechetMean_iff.1 (mem_frechetMedians_iff.1 hm)).1
  have hq_le : varFunctional id P Y o q ≤
      (1 - t) * varFunctional id P Y o m + t * varFunctional id P Y o m' := by
    have hi := integral_mono (hint q) (((hint m).const_mul (1 - t)).add ((hint m').const_mul t))
      fun ω ↦ by
        have htri := norm_add_le ((1 - t) • (Y ω - m)) (t • (Y ω - m'))
        rw [show (1 - t) • (Y ω - m) + t • (Y ω - m') = Y ω - q by dsimp [q]; module, norm_smul,
          norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht1), Real.norm_of_nonneg ht_p.le] at htri
        simp only [Pi.add_apply, id_eq, dist_eq_norm]; linarith
    change ∫ ω, (dist (Y ω) q - dist (Y ω) o) ∂P ≤ ∫ ω, ((1 - t) * (dist (Y ω) m - dist (Y ω) o)
      + t * (dist (Y ω) m' - dist (Y ω) o)) ∂P at hi
    rw [integral_add (by simpa only [id_eq] using (hint m).const_mul (1 - t))
      (by simpa only [id_eq] using (hint m').const_mul t), integral_const_mul,
      integral_const_mul] at hi; simpa only [varFunctional_def, id_eq] using hi
  have hsub := varFunctional_sub_eq (hint q) (hint m)
  have hm'_eq : varFunctional id P Y o m' = varFunctional id P Y o m := le_antisymm
    ((isTransformedFrechetMean_iff.1 (mem_frechetMedians_iff.1 hm')).2 m)
    ((isTransformedFrechetMean_iff.1 (mem_frechetMedians_iff.1 hm)).2 m')
  rw [hm'_eq] at hq_le; nlinarith

private lemma pos_volume_unit_open_set {k : ℕ} {T : Set (Euc k)} (hT_o : IsOpen T)
    (hT_sub : T ⊆ Metric.ball 0 1) {x₀ : Euc k} (hx₀ : x₀ ∈ T) : 0 < (volume T).toReal :=
  ENNReal.toReal_pos (hT_o.measure_pos volume ⟨x₀, hx₀⟩).ne'
    (lt_of_le_of_lt (measure_mono hT_sub) measure_ball_lt_top).ne

private lemma rpow_ball_density_lb {k : ℕ} (hk : 2 ≤ k) {c ζ δ : ℝ} (hc : 0 < c)
    (hζ : ζ ∈ Ioo (0 : ℝ) 1) {m : Euc k} {ρ : Euc k → ℝ}
    (hρ : ∀ z ∈ Metric.ball (0 : Euc k) δ \ {0}, c * ‖z‖ ^ (-ζ - (k : ℝ) + 1) ≤ ρ (m + z))
    {r : ℝ} (hr : r ≤ δ) {z : Euc k} (hz_p : 0 < ‖z‖) (hz_lt : ‖z‖ < r) :
    c * r ^ (-ζ - (k : ℝ) + 1) ≤ ρ (m + z) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hz_p hz_lt.le
    (by linarith [hζ.1] : -ζ - (k : ℝ) + 1 ≤ 0)) hc.le).trans (hρ z ⟨by
      simpa [Metric.mem_ball, dist_zero_right] using hz_lt.trans_le hr,
      norm_ne_zero_iff.1 hz_p.ne'⟩)

/-- Counterexample to `cor:varinequ:median` (i) (`sec_varineq_hadamard_median.tex`, lines 727–732):
continuity and $\rho(m + x) \ge c$ only on $\|x\| = \delta$ do not yield a quadratic bound on
$B(m, \delta)$. -/
theorem cor_varinequ_median_case_i_counterexample (C : ℝ) (hC : 0 < C) :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure P)
      (ρ : EuclideanSpace ℝ (Fin 2) → ℝ),
      Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
        P = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ frechetMedians P id 0 ∧
        (∀ m' ∈ frechetMedians P id 0, m' = 0) ∧
        (∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 → ContinuousAt ρ x ∧ 1 ≤ ρ x) ∧
        ∀ q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0},
          varFunctional id P id 0 q < C * ‖q‖ ^ 2 := by
  set V₀ := (volume (Metric.ball (0 : Euc 2) 1)).toReal
  have hV₀ := pos_volume_unit_open_set (k := 2) Metric.isOpen_ball Subset.rfl
    (Metric.mem_ball_self one_pos)
  set ε := min (1 / 4 : ℝ) (min (1 / (8 * V₀)) (C / (16 * V₀)))
  have hε_p : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hε_m : 4 * ε * V₀ ≤ 1 / 2 := by
    have h : ε ≤ 1 / (8 * V₀) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hε_C : (16 / 3 : ℝ) * ε * V₀ ≤ C / 3 := by
    have h : ε ≤ C / (16 * V₀) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  set R := max (2 : ℝ) (2 / C); have hR_p : 0 < R := by linarith [le_max_left (2 : ℝ) (2 / C)]
  let A₁ : Set (Euc 2) := Metric.ball 0 (1 + ε) \ Metric.closedBall 0 (1 - ε)
  let A₂ : Set (Euc 2) := Metric.ball 0 (R + 1) \ Metric.closedBall 0 R
  have hA₁_o : IsOpen A₁ := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hA₂_o : IsOpen A₂ := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hann (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
      (volume (Metric.ball (0 : Euc 2) b \ Metric.closedBall 0 a)).toReal = (b ^ 2 - a ^ 2) * V₀ :=
    by rw [← Measure.real_def, measureReal_sdiff (Metric.closedBall_subset_ball hab)
         measurableSet_closedBall measure_ball_lt_top.ne,
         ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
         Measure.addHaar_real_closedBall volume 0 (ha.trans hab.le),
         Measure.addHaar_real_closedBall volume 0 ha, finrank_euclideanSpace_fin]
       change b ^ 2 * V₀ - a ^ 2 * V₀ = _; ring
  have hA₁_v : (volume A₁).toReal = 4 * ε * V₀ :=
    (hann (1 - ε) (1 + ε) (by linarith) (by linarith)).trans (by ring)
  have hA₂_v : (volume A₂).toReal = (2 * R + 1) * V₀ :=
    (hann R (R + 1) hR_p.le (by linarith)).trans (by ring)
  set w := (1 - 4 * ε * V₀) / ((2 * R + 1) * V₀)
  have hw : 0 < w := div_pos (by linarith) (by positivity)
  let ρ : Euc 2 → ℝ := fun x ↦ A₁.indicator (fun _ ↦ (1 : ℝ)) x + A₂.indicator (fun _ ↦ w) x
  have hρ_m : Measurable ρ := (measurable_const.indicator hA₁_o.measurableSet).add
    (measurable_const.indicator hA₂_o.measurableSet)
  have hρ_nn (x : Euc 2) : 0 ≤ ρ x :=
    add_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x) (indicator_nonneg (fun _ _ ↦ hw.le) x)
  have hmemA₁ {x : Euc 2} (hx : ‖x‖ = 1) : x ∈ A₁ :=
    ⟨by simpa [Metric.mem_ball, dist_zero_right, hx] using hε_p,
     by simpa [Metric.mem_closedBall, dist_zero_right, hx] using hε_p⟩
  have hρA₁ {x : Euc 2} (hx : x ∈ A₁) : ρ x = 1 := by
    have h2 : x ∉ A₂ := fun hx2 ↦ by
      have h1 : ‖x‖ < 1 + ε := by simpa [A₁, Metric.mem_ball, dist_zero_right] using hx.1
      have h2 : R < ‖x‖ := by simpa [A₂, Metric.mem_closedBall, dist_zero_right, not_le] using hx2.2
      linarith [le_max_left (2 : ℝ) (2 / C)]
    simp [ρ, indicator_of_mem hx, indicator_of_notMem h2]
  have hint_c (S : Set (Euc 2)) (hS : IsOpen S) (r : ℝ) (hr : S ⊆ Metric.ball 0 r) (a : ℝ) :
      Integrable (S.indicator fun _ ↦ a) volume ∧
        ∫ x, S.indicator (fun _ ↦ a) x ∂volume = a * (volume S).toReal :=
    ⟨(integrableOn_const (hs := (lt_of_le_of_lt (measure_mono hr)
      measure_ball_lt_top).ne)).integrable_indicator hS.measurableSet, by
      rw [integral_indicator hS.measurableSet, setIntegral_const, smul_eq_mul, mul_comm,
        Measure.real_def]⟩
  obtain ⟨hi₁, hI₁⟩ := hint_c A₁ hA₁_o (1 + ε) sdiff_subset 1
  obtain ⟨hi₂, hI₂⟩ := hint_c A₂ hA₂_o (R + 1) sdiff_subset w
  let P : Measure (Euc 2) := volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
  have hiρ : Integrable ρ volume := hi₁.add hi₂
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hiρ (ae_of_all _ hρ_nn)]
    change ENNReal.ofReal (∫ x, (A₁.indicator (fun _ ↦ (1 : ℝ)) x +
      A₂.indicator (fun _ ↦ w) x) ∂volume) = 1
    rw [integral_add hi₁ hi₂, hI₁, hI₂, hA₁_v, hA₂_v, show 1 * (4 * ε * V₀) +
      w * ((2 * R + 1) * V₀) = 1 by dsimp [w]; rw [div_mul_cancel₀ _ (by positivity)]; ring,
      ENNReal.ofReal_one]⟩
  have hint_id (q : Euc 2) := integrable_dist_sub_const (P := P) aemeasurable_id 0 q
  have hi_a (q : Euc 2) : Integrable (fun x : Euc 2 ↦ ρ x * (‖x - q‖ - ‖x‖)) volume := by
    change Integrable (fun x : Euc 2 ↦ ρ x • (‖x - q‖ - ‖x‖)) volume
    rw [← TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_m.aemeasurable
      (ae_of_all _ hρ_nn)]; simpa [dist_eq_norm] using hint_id q
  have hi_sum (q : Euc 2) : Integrable (fun x : Euc 2 ↦ (‖x - q‖ + ‖x + q‖ - 2 * ‖x‖) * ρ x)
      volume := ((hi_a q).add (by simpa [sub_neg_eq_add] using hi_a (-q))).congr
        (ae_of_all _ fun _ ↦ by dsimp; ring)
  have hvar_eq (q : Euc 2) : 2 * varFunctional id P id 0 q =
      ∫ x : Euc 2, (‖x - q‖ + ‖x + q‖ - 2 * ‖x‖) * ρ x ∂volume := by
    have he1 : varFunctional id P id 0 q = ∫ x : Euc 2, ρ x * (‖x - q‖ - ‖x‖) ∂volume := by
      rw [varFunctional_def, TauCeti.Probability.integral_withDensity_ofReal hρ_m.aemeasurable
        (ae_of_all _ hρ_nn)]; simp [id_eq, dist_eq_norm, smul_eq_mul]
    have he2 : varFunctional id P id 0 q = ∫ x : Euc 2, ρ x * (‖x + q‖ - ‖x‖) ∂volume := by
      rw [he1, ← (Measure.measurePreserving_neg (volume : Measure (Euc 2))).integral_comp
        (MeasurableEquiv.neg (Euc 2)).measurableEmbedding]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hsym : ρ (-x) = ρ x := by
        simp [ρ, indicator, A₁, A₂, Metric.mem_ball, Metric.mem_closedBall]
      change ρ (-x) * (‖-x - q‖ - ‖-x‖) = _
      rw [hsym, show -x - q = -(x + q) by abel, norm_neg, norm_neg]
    rw [two_mul]; nth_rw 1 [he2]; rw [he1,
      ← integral_add (by simpa [sub_neg_eq_add] using hi_a (-q)) (hi_a q)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp; ring)
  have hpos_all (q : Euc 2) (hq0 : q ≠ 0) : 0 < varFunctional id P id 0 q := by
    let x₁ : Euc 2 := (-q 1) • EuclideanSpace.single 0 1 + (q 0) • EuclideanSpace.single 1 1
    let x₀ : Euc 2 := ‖q‖⁻¹ • x₁
    have hx₀_n : ‖x₀‖ = 1 := by
      have hsq : ‖x₁‖ ^ 2 = ‖q‖ ^ 2 := by
        rw [norm_sq_add_single (by decide : (0 : Fin 2) ≠ 1), EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two]; simp; ring
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg q)),
        ← Real.sqrt_sq (norm_nonneg x₁), hsq, Real.sqrt_sq (norm_nonneg q),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hq0)]
    have hx₀_i : ⟪x₀, q⟫_ℝ = 0 := by
      simp [x₀, x₁, real_inner_smul_left, inner_add_left, EuclideanSpace.inner_single_left]; ring
    have hx₀_p : 0 < ‖x₀ - q‖ + ‖x₀ + q‖ - 2 * ‖x₀‖ := by
      have h1 : 1 < ‖x₀ - q‖ := by
        nlinarith [norm_sub_sq_real x₀ q, sq_pos_of_pos (norm_pos_iff.2 hq0), norm_nonneg (x₀ - q)]
      have h2 : 1 < ‖x₀ + q‖ := by
        nlinarith [norm_add_sq_real x₀ q, sq_pos_of_pos (norm_pos_iff.2 hq0), norm_nonneg (x₀ + q)]
      linarith
    have hpi : 0 < ∫ x : Euc 2, (‖x - q‖ + ‖x + q‖ - 2 * ‖x‖) * ρ x ∂volume :=
      (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ mul_nonneg (sub_nonneg.2
        (two_mul_norm_le_add_symm x q)) (hρ_nn x)) (hi_sum q)).2
        (((hA₁_o.inter (isOpen_lt continuous_const (((continuous_id.sub continuous_const).norm.add
          (continuous_id.add continuous_const).norm).sub
          (continuous_const.mul continuous_norm)))).measure_pos volume
            ⟨x₀, hmemA₁ hx₀_n, hx₀_p⟩).trans_le (measure_mono fun x hx ↦ by
              simpa [Function.mem_support, hρA₁ hx.1] using hx.2.ne'))
    linarith [hvar_eq q]
  refine ⟨P, hP_prob, ρ, hρ_m, hρ_nn, rfl, ?_, fun q hq ↦ by_contra fun hq0 ↦ ?_,
    fun x hx ↦ ⟨continuousAt_const.congr (EventuallyEq.symm (eventually_of_mem
      (hA₁_o.mem_nhds (hmemA₁ hx)) fun _ hz ↦ hρA₁ hz)), (hρA₁ (hmemA₁ hx)).ge⟩, fun q hq ↦ ?_⟩
  · rw [mem_frechetMedians_iff, isTransformedFrechetMean_iff_zero_le hint_id]
    intro q; by_cases hq0 : q = 0; · subst hq0; simp [varFunctional_def]
    exact (hpos_all q hq0).le
  · have hle0 : varFunctional id P id 0 q ≤ 0 := by
      simpa [varFunctional_def] using
        (isTransformedFrechetMean_iff.1 (mem_frechetMedians_iff.1 hq)).2 0
    linarith [hpos_all q hq0]
  · have hle_bd (x : Euc 2) (hx : 0 < ‖x‖) : ‖x - q‖ + ‖x + q‖ - 2 * ‖x‖ ≤ ‖q‖ ^ 2 / ‖x‖ := by
      have hp : ‖x - q‖ ^ 2 + ‖x + q‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖q‖ ^ 2) := by
        rw [norm_sub_sq_real, norm_add_sq_real]; ring
      have h3 : (2 * ‖x‖ + ‖q‖ ^ 2 / ‖x‖) ^ 2 = 4 * (‖x‖ ^ 2 + ‖q‖ ^ 2) + (‖q‖ ^ 2 / ‖x‖) ^ 2 :=
        by field_simp [hx.ne']; ring
      linarith [le_of_sq_le_sq (show (‖x - q‖ + ‖x + q‖) ^ 2 ≤ (2 * ‖x‖ + ‖q‖ ^ 2 / ‖x‖) ^ 2 by
        nlinarith [sq_nonneg (‖x - q‖ - ‖x + q‖), sq_nonneg (‖q‖ ^ 2 / ‖x‖)]) (by positivity)]
    have hmono := integral_mono (hi_sum q) ((hi₁.const_mul ((4 / 3 : ℝ) * ‖q‖ ^ 2)).add
      (hi₂.const_mul (‖q‖ ^ 2 / R))) fun x ↦ by
        simp only [Pi.add_apply, ρ, mul_add]; refine add_le_add ?_ ?_
        · by_cases h1 : x ∈ A₁
          · have hx_ge : 1 - ε < ‖x‖ := by
              simpa [A₁, Metric.mem_closedBall, dist_zero_right] using h1.2
            rw [indicator_of_mem h1, mul_one]
            exact (hle_bd x (by linarith)).trans ((div_le_iff₀ (by linarith)).2 (by nlinarith))
          · simp [indicator_of_notMem h1]
        · by_cases h2 : x ∈ A₂
          · have hx_ge : R < ‖x‖ := by
              simpa [A₂, Metric.mem_closedBall, dist_zero_right] using h2.2
            rw [indicator_of_mem h2]; exact mul_le_mul_of_nonneg_right
              ((hle_bd x (by linarith)).trans (div_le_div_of_nonneg_left (sq_nonneg _) hR_p
                hx_ge.le)) hw.le
          · simp [indicator_of_notMem h2]
    change ∫ x, _ ≤ ∫ x, ((4 / 3 : ℝ) * ‖q‖ ^ 2 * A₁.indicator (fun _ ↦ (1 : ℝ)) x +
      ‖q‖ ^ 2 / R * A₂.indicator (fun _ ↦ w) x) ∂volume at hmono
    rw [integral_add (hi₁.const_mul _) (hi₂.const_mul _), integral_const_mul, integral_const_mul,
      hI₁, hI₂, hA₁_v, hA₂_v, ← hvar_eq q,
      show (4 / 3 : ℝ) * ‖q‖ ^ 2 * (1 * (4 * ε * V₀)) + ‖q‖ ^ 2 / R * (w * ((2 * R + 1) * V₀)) =
        ((16 / 3 : ℝ) * ε * V₀ + (1 - 4 * ε * V₀) / R) * ‖q‖ ^ 2 by
          dsimp [w]; rw [div_mul_cancel₀ _ (by positivity)]; ring] at hmono
    have hR_C : 1 / R ≤ C / 2 := (div_le_iff₀ hR_p).2
      (by nlinarith [le_max_right (2 : ℝ) (2 / C), mul_div_cancel₀ (2 : ℝ) hC.ne'])
    have hbd1 : (1 - 4 * ε * V₀) / R ≤ C / 2 := (div_le_div_of_nonneg_right
      (by linarith [mul_pos hε_p hV₀]) hR_p.le).trans hR_C
    nlinarith [sq_pos_of_pos (norm_pos_iff.2 hq.2)]

/-- Repaired Corollary `cor:varinequ:median` (i): $\rho(m + x) \ge c$ on $B(0, \delta)$ yields
a quadratic variance inequality on $B(m, \delta)$ with constant scaling as $c \delta^{k-1}$. -/
theorem cor_varinequ_median_case_i_repaired {k : ℕ} (hk : 2 ≤ k) {δ c : ℝ} (hδ : 0 < δ)
    (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {Y : Ω → EuclideanSpace ℝ (Fin k)} {ρ : EuclideanSpace ℝ (Fin k) → ℝ},
        AEMeasurable ρ volume → 0 ≤ᵐ[volume] ρ →
        HasLaw Y (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) P →
        ∀ {o m : EuclideanSpace ℝ (Fin k)}, m ∈ frechetMedians P Y o →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) δ, c ≤ ρ (m + x)) →
        (∀ m' ∈ frechetMedians P Y o, m' = m) ∧
          ∀ q ∈ Metric.ball m δ, C * ‖q - m‖ ^ 2 ≤ varFunctional id P Y m q := by
  let T₀ : Set (Euc k) := {u | ‖u‖ ∈ Ioo (1 / 2 : ℝ) 1 ∧ |u ⟨0, by omega⟩| < 1 / 4}
  have hT₀_o : IsOpen T₀ := (isOpen_Ioo.preimage continuous_norm).inter
    (isOpen_Iio.preimage ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) ⟨0, by omega⟩).abs))
  let x₀ : Euc k := (3 / 4 : ℝ) • EuclideanSpace.single ⟨1, by omega⟩ 1
  have hx₀_0 : x₀ ⟨0, by omega⟩ = 0 := by
    rw [show x₀ ⟨0, by omega⟩ = ⟪EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), x₀⟫_ℝ by
      simp [EuclideanSpace.inner_single_left]]
    simp [x₀, real_inner_smul_right, EuclideanSpace.orthonormal_single.inner_eq_zero]
  have hT₀_v := pos_volume_unit_open_set hT₀_o (fun _ hu ↦ by simpa [dist_zero_right] using hu.1.2)
    (⟨⟨by simp [x₀, norm_smul]; norm_num, by simp [x₀, norm_smul]; norm_num⟩,
      by rw [hx₀_0, abs_zero]; norm_num⟩ : x₀ ∈ T₀)
  set C₀ : ℝ := (3 / 256 : ℝ) * (volume T₀).toReal * c * δ ^ (k - 1)
  refine ⟨C₀, by positivity, ?_⟩
  intro Ω _ P _ Y ρ _ _ hY_law o m hm hρ_lb
  have hquad : ∀ q ∈ Metric.ball m δ, C₀ * ‖q - m‖ ^ 2 ≤ varFunctional id P Y m q := fun q hq ↦ by
    by_cases hqm : q = m; · subst hqm; simp [varFunctional_def]
    have hη : (Real.sqrt (3 / 64)) ^ 2 = 3 / 64 := Real.sq_sqrt (by norm_num)
    have hvi := varFunctional_id_ge_of_coord0_template (by omega : 1 ≤ k) hY_law hm hqm
      hT₀_o.measurableSet hδ (Real.sqrt_pos.2 (by norm_num)) (by positivity) hc.le (M := 2 * δ)
      (η := Real.sqrt (3 / 64)) (b := c) fun x u hu _ hxv ↦ by
        have hx_lo : δ / 2 < ‖x‖ := by nlinarith [hu.1.1]
        have hx_hi : ‖x‖ < δ := by nlinarith [hu.1.2]
        have hmax := max_dist_le_two_mul m q x hδ.le hx_hi.le
          (by simpa [Metric.mem_ball, dist_eq_norm] using hq : ‖q - m‖ < δ).le
        have h1 : max (‖x‖ ^ 2) (‖m + x - q‖ ^ 2) ≤ 4 * δ ^ 2 := max_le (by nlinarith)
          (sq_le_sq' (by linarith [norm_nonneg (m + x - q)])
            ((dist_eq_norm (m + x) q).symm ▸ (le_max_right _ _).trans hmax) |>.trans_eq (by ring))
        have h2 : ⟪x, ‖q - m‖⁻¹ • (q - m)⟫_ℝ ^ 2 ≤ δ ^ 2 / 16 := by
          have : |⟪x, ‖q - m‖⁻¹ • (q - m)⟫_ℝ| < δ / 4 := by
            rw [hxv, abs_mul, abs_of_pos hδ]; nlinarith [hu.2]
          nlinarith [sq_abs ⟪x, ‖q - m‖⁻¹ • (q - m)⟫_ℝ, abs_nonneg ⟪x, ‖q - m‖⁻¹ • (q - m)⟫_ℝ]
        refine ⟨by rw [hη]; nlinarith, hmax,
          hρ_lb x (by simpa [Metric.mem_ball, dist_zero_right] using hx_hi)⟩
    rw [hη] at hvi
    have hpow : δ⁻¹ * δ ^ k = δ ^ (k - 1) := by
      rw [show δ ^ k = δ * δ ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]]
      field_simp [hδ.ne']
    linarith [show (1 / 2 : ℝ) * (3 / 64) * ‖q - m‖ ^ 2 * (2 * δ)⁻¹ *
      (c * δ ^ k * (volume T₀).toReal) = C₀ * ‖q - m‖ ^ 2 by dsimp [C₀]; rw [← hpow]; ring]
  exact ⟨unique_frechetMedian_of_ball_rpow_bound (C := C₀) (p := 2) hm hδ (by positivity)
    (fun q hq ↦ by simpa [Real.rpow_two] using hquad q hq), hquad⟩

/-- Corollary `cor:varinequ:median` (ii): $\rho(m + x) \ge c \|x\|^{-\zeta - k + 1}$ on
$B(0, \delta) \setminus \{0\}$ yields
$\mathbb{E}[\|Y - q\| - \|Y - m\|] \ge C \|q - m\|^{2 - \zeta}$ on $B(m, \delta)$ with $C > 0$
independent of $\delta$. -/
theorem cor_varinequ_median_case_ii {k : ℕ} (hk : 2 ≤ k) {c ζ : ℝ} (hc : 0 < c)
    (hζ : ζ ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {Y : Ω → EuclideanSpace ℝ (Fin k)} {ρ : EuclideanSpace ℝ (Fin k) → ℝ},
        AEMeasurable ρ volume → 0 ≤ᵐ[volume] ρ →
        HasLaw Y (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) P →
        ∀ {o m : EuclideanSpace ℝ (Fin k)}, m ∈ frechetMedians P Y o →
        ∀ {δ : ℝ}, 0 < δ →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) δ \ {0},
          c * ‖x‖ ^ (-ζ - (k : ℝ) + 1) ≤ ρ (m + x)) →
        (∀ m' ∈ frechetMedians P Y o, m' = m) ∧
          ∀ q ∈ Metric.ball m δ, C * ‖q - m‖ ^ (2 - ζ) ≤ varFunctional id P Y m q := by
  let B₁ : Set (Euc k) :=
    {u | ‖u‖ ∈ Ioo (3 / 4 : ℝ) 1 ∧ u ⟨0, by omega⟩ ∈ Ioo 0 ((2 / Real.sqrt 5) * ‖u‖)}
  have hc0 : Continuous (fun u : Euc k ↦ u ⟨0, by omega⟩) :=
    PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) ⟨0, by omega⟩
  have hB₁_o : IsOpen B₁ := (isOpen_Ioo.preimage continuous_norm).inter
    ((isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 (continuous_const.mul continuous_norm)))
  let x₀ : Euc k := (3 / 5 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ 1 +
    (3 / 5 : ℝ) • EuclideanSpace.single ⟨1, by omega⟩ 1
  have hx₀_sq : ‖x₀‖ ^ 2 = 18 / 25 := by
    dsimp [x₀]; rw [norm_sq_add_single (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, _⟩)]
    norm_num
  have hx₀_0 : x₀ ⟨0, by omega⟩ = 3 / 5 := by
    rw [show x₀ ⟨0, by omega⟩ = ⟪EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), x₀⟫_ℝ by
      simp [EuclideanSpace.inner_single_left]]
    simp [x₀, inner_add_right, real_inner_smul_right,
      EuclideanSpace.orthonormal_single.inner_eq_zero]
  have hB₁_v := pos_volume_unit_open_set hB₁_o (fun _ hu ↦ by simpa [dist_zero_right] using hu.1.2)
    (⟨⟨by nlinarith [norm_nonneg x₀], by nlinarith [norm_nonneg x₀]⟩, hx₀_0 ▸ by norm_num,
      by rw [← sq_lt_sq₀ (by rw [hx₀_0]; norm_num) (by positivity), mul_pow, div_pow,
        Real.sq_sqrt (by norm_num), hx₀_sq, hx₀_0]; norm_num⟩ : x₀ ∈ B₁)
  set C₀ : ℝ := (1 / 20 : ℝ) * (volume B₁).toReal * c
  refine ⟨C₀, by positivity, ?_⟩
  intro Ω _ P _ Y ρ _ _ hY_law o m hm δ hδ hρ_lb
  have hbd : ∀ q ∈ Metric.ball m δ, C₀ * ‖q - m‖ ^ (2 - ζ) ≤ varFunctional id P Y m q := fun q hq ↦
    by
    by_cases hqm : q = m
    · subst hqm; simp [varFunctional_def, Real.zero_rpow (by linarith [hζ.2] : (2 - ζ : ℝ) ≠ 0)]
    have hr := norm_pos_iff.2 (sub_ne_zero.2 hqm)
    have hr_lt : ‖q - m‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hq
    have hη : ((Real.sqrt 5)⁻¹) ^ 2 = 1 / 5 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hvi := varFunctional_id_ge_of_coord0_template (by omega : 1 ≤ k) hY_law hm hqm
      hB₁_o.measurableSet hr (by positivity) (by positivity) (by positivity)
      (b := c * ‖q - m‖ ^ (-ζ - (k : ℝ) + 1)) (η := (Real.sqrt 5)⁻¹) (M := 2 * ‖q - m‖)
      fun x u hu hx_n hxv ↦ by
        have hx_pos : 0 < ‖x‖ := by rw [hx_n]; exact mul_pos hr (by linarith [hu.1.1])
        have hx_lt : ‖x‖ < ‖q - m‖ := by rw [hx_n]; nlinarith [hu.1.2]
        have ht_sq : 5 * (u ⟨0, by omega⟩) ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
          have hsq := (sq_le_sq₀ hu.2.1.le (by positivity)).2 hu.2.2.le
          rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith
        have hxq_sq : ‖m + x - q‖ ^ 2 = ‖q - m‖ ^ 2 * (‖u‖ ^ 2 - 2 * u ⟨0, by omega⟩ + 1) := by
          have hinner_qm : ⟪x, q - m⟫_ℝ = ‖q - m‖ * ⟪x, ‖q - m‖⁻¹ • (q - m)⟫_ℝ := by
            rw [real_inner_smul_right]; field_simp [hr.ne']
          rw [show m + x - q = x - (q - m) by abel, norm_sub_sq_real, hinner_qm, hx_n, hxv]; ring
        have hcond2 : 5 * (u ⟨0, by omega⟩) ^ 2 - 2 * u ⟨0, by omega⟩ + 1 ≤ 4 * ‖u‖ ^ 2 := by
          rcases le_or_gt (u ⟨0, by omega⟩) (1 / 2) with h1 | h1 <;> nlinarith [hu.2.1, hu.1.1]
        have hmax_s := max_le
          (by nlinarith [sq_nonneg ‖q - m‖] :
            (‖q - m‖ * ‖u‖) ^ 2 ≤ 5 * (‖q - m‖ ^ 2 * (‖u‖ ^ 2 - (u ⟨0, by omega⟩) ^ 2)))
          (by nlinarith [sq_nonneg ‖q - m‖] : ‖q - m‖ ^ 2 * (‖u‖ ^ 2 - 2 * u ⟨0, by omega⟩ + 1) ≤
            5 * (‖q - m‖ ^ 2 * (‖u‖ ^ 2 - (u ⟨0, by omega⟩) ^ 2)))
        refine ⟨?_, max_dist_le_two_mul m q x hr.le hx_lt.le le_rfl,
          rpow_ball_density_lb hk hc hζ hρ_lb hr_lt.le hx_pos hx_lt⟩
        rw [hη, hxq_sq, show ‖x‖ ^ 2 - ⟪x, ‖q - m‖⁻¹ • (q - m)⟫_ℝ ^ 2 =
          ‖q - m‖ ^ 2 * (‖u‖ ^ 2 - (u ⟨0, by omega⟩) ^ 2) by rw [hx_n, hxv]; ring, hx_n]; linarith
    rw [hη] at hvi
    have hrpow : ‖q - m‖ * (‖q - m‖ ^ (-ζ - (k : ℝ) + 1) * ‖q - m‖ ^ (k : ℝ)) = ‖q - m‖ ^ (2 - ζ) :=
      by rw [← Real.rpow_add hr, show (-ζ - (k : ℝ) + 1 + (k : ℝ)) = 1 - ζ by ring,
           ← Real.rpow_one_add' hr.le (by linarith [hζ.2] : (1 : ℝ) + (1 - ζ) ≠ 0)]; ring_nf
    refine (le_of_eq ?_).trans hvi
    dsimp [C₀]; rw [← hrpow, Real.rpow_natCast]; field_simp [hr.ne']; ring
  exact ⟨unique_frechetMedian_of_ball_rpow_bound (C := C₀) (p := 2 - ζ) hm hδ (by positivity) hbd,
    hbd⟩

/-- Remark (i) after `cor:varinequ:median` (`lines 826–831`):
$\mathbb{P}(d(Y, m) \le x) \ge c_{k,\zeta} x^{1 - \zeta}$ for all $x \in [0, \delta]$. -/
theorem cor_varinequ_median_remark_ball_prob {k : ℕ} (hk : 2 ≤ k) {c ζ : ℝ} (hc : 0 < c)
    (hζ : ζ ∈ Ioo (0 : ℝ) 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {Y : Ω → EuclideanSpace ℝ (Fin k)} {ρ : EuclideanSpace ℝ (Fin k) → ℝ},
        AEMeasurable ρ volume → 0 ≤ᵐ[volume] ρ →
        HasLaw Y (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) P →
        ∀ {m : EuclideanSpace ℝ (Fin k)} {δ : ℝ}, 0 < δ →
        (∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) δ \ {0},
          c * ‖z‖ ^ (-ζ - (k : ℝ) + 1) ≤ ρ (m + z)) →
        ∀ x ∈ Icc (0 : ℝ) δ, c₀ * x ^ (1 - ζ) ≤ P.real {ω | dist (Y ω) m ≤ x} := by
  let T : Set (Euc k) := Metric.ball 0 1 \ {0}
  have hT_v : (volume T).toReal = (volume (Metric.ball (0 : Euc k) 1)).toReal := by
    have : Nontrivial (Euc k) := by have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩; infer_instance
    rw [measure_sdiff (singleton_subset_iff.2 (Metric.mem_ball_self one_pos))
      (measurableSet_singleton 0).nullMeasurableSet (by simp), measure_singleton, tsub_zero]
  refine ⟨c * (volume T).toReal, mul_pos hc (hT_v ▸
    pos_volume_unit_open_set Metric.isOpen_ball Subset.rfl (Metric.mem_ball_self one_pos)), ?_⟩
  intro Ω _ P _ Y ρ _ _ hY_law m δ _ hρ_lb x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_p
  · rw [Real.zero_rpow (by linarith [hζ.2] : (1 - ζ : ℝ) ≠ 0), mul_zero]; exact measureReal_nonneg
  · have hT_m : MeasurableSet T := Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton 0)
    have hprob := probReal_preimage_ge_of_density_lb hY_law hT_m
      (LinearIsometryEquiv.refl ℝ (Euc k)) m hx_p (b := c * x ^ (-ζ - (k : ℝ) + 1))
      (by positivity) fun z hz ↦ by
        change x⁻¹ • z ∈ T at hz
        have h1 : ‖x⁻¹ • z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_p.le),
          inv_mul_lt_iff₀ hx_p, mul_one] at h1
        have hz_ne : z ≠ 0 := fun h0 ↦ hz.2 (by simp [h0])
        exact rpow_ball_density_lb hk hc hζ hρ_lb hx.2 (norm_pos_iff.2 hz_ne) h1
    have hsub : {ω | x⁻¹ • (LinearIsometryEquiv.refl ℝ (Euc k)) (Y ω - m) ∈ T} ⊆
        {ω | dist (Y ω) m ≤ x} := fun ω hω ↦ by
      have h1 : ‖x⁻¹ • (Y ω - m)‖ < 1 := by simpa [T, Metric.mem_ball, dist_zero_right] using hω.1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_p.le), inv_mul_lt_iff₀ hx_p,
        mul_one, ← dist_eq_norm] at h1; exact h1.le
    have hrpow : c * x ^ (-ζ - (k : ℝ) + 1) * x ^ k = c * x ^ (1 - ζ) := by
      rw [← Real.rpow_natCast x k, mul_assoc, ← Real.rpow_add hx_p]; ring_nf
    exact ((le_of_eq (by rw [mul_right_comm c _ (x ^ (1 - ζ)), ← hrpow])).trans hprob).trans
      (measureReal_mono hsub (measure_ne_top P _))

/-- Remark (ii) after `cor:varinequ:median` (`sec_varineq_hadamard_median.tex:832-843`):
comparing `cor:varinequ:median` with `cor:varinequ` via $\tau(x) = x^\alpha$ ($\alpha \in (1, 2]$,
$\zeta \in [\alpha - 1, 1)$, $\beta = \zeta + 1 - \alpha$): whenever $\mathbb{P}(d(Y, m) \le x)
\ge c\, x^{1 - \zeta}$ on $[0, \delta]$ for a $\tau$-Fréchet mean $m$, `cor:varinequ` yields the
lower growth rate $\tilde c\, d(q, m)^{1 + \alpha - \zeta}$ on a ball around $m$. -/
theorem cor_varinequ_median_remark_rpow_comparison {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} (hY : Measurable Y)
    {α ζ : ℝ} (hα : α ∈ Ioc (1 : ℝ) 2) (hζ : ζ ∈ Ico (α - 1) 1)
    {o m : Q} (hint : Integrable (fun ω ↦ tauDeriv (fun x : ℝ ↦ x ^ α) (dist (Y ω) o)) P)
    (hm : IsTransformedFrechetMean (fun x : ℝ ↦ x ^ α) P Y o m)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hball : ∀ x ∈ Icc (0 : ℝ) δ, c * x ^ (1 - ζ) ≤ P.real {ω | dist (Y ω) m ≤ x}) :
    let τ : ℝ → ℝ := fun x ↦ x ^ α
    let β : ℝ := ζ + 1 - α
    β ∈ Ico (0 : ℝ) 1 ∧
      0 < Filter.liminf (fun x : ℝ ↦
        ENNReal.ofReal (tauRightSecondDeriv τ (2 * x) *
          P.real {ω | dist (Y ω) m ≤ x} / x ^ (-β))) (𝓝[>] 0) ∧
      ∃ c_tilde δ' : ℝ, 0 < c_tilde ∧ 0 < δ' ∧
        ∀ q ∈ Metric.ball m δ',
          c_tilde * dist q m ^ (1 + α - ζ) ≤ varFunctional τ P Y m q := by
  intro τ β
  have hτ : IsClassS0Plus τ := isClassS0Plus_rpow ⟨hα.1.le, hα.2⟩
  have hβ_mem : β ∈ Ico (0 : ℝ) 1 :=
    ⟨by dsimp [β]; linarith [hζ.1], by dsimp [β]; linarith [hζ.2, hα.1]⟩
  have h2d_eq : ∀ u : ℝ, 0 < u →
      tauRightSecondDeriv τ u = α * (α - 1) * u ^ (α - 2) := fun u hu ↦ by
    have hderiv_ev : tauDeriv τ =ᶠ[𝓝[>] u] fun x : ℝ ↦ α * x ^ (α - 1) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [tauDeriv_of_pos (hu.trans hx), Real.deriv_rpow_const]
    have hderiv_at : tauDeriv τ u = α * u ^ (α - 1) := by
      rw [tauDeriv_of_pos hu, Real.deriv_rpow_const]
    have hd : HasDerivAt (fun x : ℝ ↦ α * x ^ (α - 1)) (α * ((α - 1) * u ^ (α - 1 - 1))) u :=
      (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul α
    rw [tauRightSecondDeriv_def]
    rw [(hasRightDerivAt_iff.2
      (hd.hasDerivWithinAt.congr_of_eventuallyEq hderiv_ev hderiv_at)).rightDeriv_eq]
    ring_nf
  have htop : tauFlatThreshold τ = ⊤ := by
    rw [tauFlatThreshold_def]
    have hempty : {r : ℝ≥0∞ | ∃ x : ℝ, 0 < x ∧ ENNReal.ofReal x = r ∧
        tauRightSecondDeriv τ x = 0} = ∅ := by
      ext r
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx _ hz
      rw [h2d_eq x hx] at hz
      have hpos : 0 < α * (α - 1) * x ^ (α - 2) :=
        mul_pos (mul_pos (zero_lt_one.trans hα.1) (sub_pos.2 hα.1)) (Real.rpow_pos_of_pos hx _)
      exact hpos.ne' hz
    rw [hempty, sInf_empty]
  have hthr_pos : 0 < P.real {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} := by
    have huniv : {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} = univ := by
      ext ω; simp [htop]
    rw [huniv, probReal_univ]; norm_num
  set K : ℝ := α * (α - 1) * (2 : ℝ) ^ (α - 2) * c
  have hK_pos : 0 < K :=
    mul_pos (mul_pos (mul_pos (zero_lt_one.trans hα.1) (sub_pos.2 hα.1))
      (Real.rpow_pos_of_pos zero_lt_two _)) hc
  have hev_ge : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal K ≤ ENNReal.ofReal (tauRightSecondDeriv τ (2 * x) *
        P.real {ω | dist (Y ω) m ≤ x} / x ^ (-β)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
    have hx_pos : 0 < x := hx.1
    have hx_le : x ≤ δ := hx.2.le
    refine ENNReal.ofReal_le_ofReal ?_
    rw [h2d_eq (2 * x) (mul_pos zero_lt_two hx_pos),
      Real.mul_rpow (by norm_num) hx_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hx_pos.le, neg_neg]
    have hprob_x : c * x ^ (1 - ζ) ≤ P.real {ω | dist (Y ω) m ≤ x} := hball x ⟨hx_pos.le, hx_le⟩
    have hpow_comb : x ^ (α - 2) * x ^ (1 - ζ) * x ^ β = 1 := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, show α - 2 + (1 - ζ) + β = 0 by
        dsimp [β]; ring, Real.rpow_zero]
    have hpre_nn : 0 ≤ α * (α - 1) * ((2 : ℝ) ^ (α - 2) * x ^ (α - 2)) :=
      mul_nonneg (mul_nonneg (zero_lt_one.trans hα.1).le (sub_pos.2 hα.1).le)
        (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hx_pos.le _))
    have hmul1 := mul_le_mul_of_nonneg_left hprob_x hpre_nn
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 (Real.rpow_nonneg hx_pos.le β)
    calc K = (α * (α - 1) * (2 : ℝ) ^ (α - 2) * c) *
          (x ^ (α - 2) * x ^ (1 - ζ) * x ^ β) := by rw [hpow_comb, mul_one]
      _ = α * (α - 1) * ((2 : ℝ) ^ (α - 2) * x ^ (α - 2)) * (c * x ^ (1 - ζ)) * x ^ β := by
          ring
      _ ≤ _ := by simpa [mul_assoc] using hmul2
  have hlim : 0 < Filter.liminf (fun x : ℝ ↦
      ENNReal.ofReal (tauRightSecondDeriv τ (2 * x) *
        P.real {ω | dist (Y ω) m ≤ x} / x ^ (-β))) (𝓝[>] 0) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 hK_pos)
      (Filter.le_liminf_of_le (by isBoundedDefault) hev_ge)
  obtain ⟨_, c₂, _, _, δ', _, hc₂_pos, _, _, hδ'_pos, hnear, -⟩ :=
    varFunctional_bounds_near_and_far hY hτ hint hm hthr_pos hβ_mem (Or.inr hlim)
  have hexp : 2 - β = 1 + α - ζ := by dsimp [β]; ring
  refine ⟨hβ_mem, hlim, c₂, δ', hc₂_pos, hδ'_pos, fun q hq ↦ ?_⟩
  simpa only [hexp] using (hnear q hq).1

end EuclideanMedianCorollaries

end

end Papers.arxiv_2310_13668
