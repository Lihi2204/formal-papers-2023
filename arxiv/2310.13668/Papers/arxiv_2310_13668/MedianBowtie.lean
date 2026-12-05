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
public import PaperLib.Geometry.Metric.CATZeroAngle
import Papers.arxiv_2310_13668.GConvexity
import Papers.arxiv_2310_13668.GConvexityCharacterization
import Papers.arxiv_2310_13668.StrongConvexity
import Papers.arxiv_2310_13668.GConvexSecondDeriv
import Papers.arxiv_2310_13668.SemiTaylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bowtie Variance Inequality and First Variational Formulas for Fréchet Medians

Formalization of `thm:near:median`, Hilbert bowtie identities (`rem:near:median` (i)), and
CAT(0) first variational formulas (`rem:near:median` (ii)) in Section 6.3
(`sec_varineq_hadamard_median.tex`) of Christof Schötz, *Variance Inequalities for Transformed
Fréchet Means in Hadamard Spaces*, `arXiv:2310.13668v1`.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2310_13668

noncomputable section

private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-! ### Measurability of `bowtieComplement` and median variance inequality (`thm:near:median`) -/

section BowtieAndTheorem

variable {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
  [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q}

private lemma right_left_deriv_eq_of_eqOn {f g : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (h : EqOn f g (Icc 0 L)) : rightDeriv f 0 = rightDeriv g 0 ∧ leftDeriv f L = leftDeriv g L := by
  rw [rightDeriv_def, rightDeriv_def, leftDeriv_def, leftDeriv_def]
  exact ⟨Filter.EventuallyEq.derivWithin_eq (eventually_of_mem (Icc_mem_nhdsGT hL) h)
    (h (left_mem_Icc.2 hL.le)), Filter.EventuallyEq.derivWithin_eq
    (eventually_of_mem (Icc_mem_nhdsLT hL) h) (h (right_mem_Icc.2 hL.le))⟩

omit [MeasurableSpace Q] [BorelSpace Q] in
private lemma dist_catZeroUnitGeodesic_left {p q : Q} {t : ℝ} (ht : t ∈ Icc 0 (dist p q)) :
    dist p (catZeroUnitGeodesic p q t) = t := by
  simpa [catZeroUnitGeodesic_zero, abs_of_nonneg ht.1] using (isUnitSpeedGeodesicOn_iff.1
    (isUnitSpeedGeodesicOn_catZeroUnitGeodesic p q)).2 0 (left_mem_Icc.2 (ht.1.trans ht.2)) t ht

omit [MeasurableSpace Q] [BorelSpace Q] in
private lemma hasDeriv_dist_endpoints {p q : Q} (hpq : p ≠ q) (y : Q) :
    (HasRightDerivAt (fun t ↦ dist y (catZeroUnitGeodesic p q t))
      (rightDeriv (fun t ↦ dist y (catZeroUnitGeodesic p q t)) 0) 0 ∧
      |rightDeriv (fun t ↦ dist y (catZeroUnitGeodesic p q t)) 0| ≤ 1) ∧
    (HasLeftDerivAt (fun t ↦ dist y (catZeroUnitGeodesic p q t))
      (leftDeriv (fun t ↦ dist y (catZeroUnitGeodesic p q t)) (dist p q)) (dist p q) ∧
      |leftDeriv (fun t ↦ dist y (catZeroUnitGeodesic p q t)) (dist p q)| ≤ 1) :=
  let hL := dist_pos.2 hpq
  let hg := isGConvexOn_dist_geodesic (isUnitSpeedGeodesicOn_catZeroUnitGeodesic p q) y
  ⟨hasRightDerivAt_of_isGConvexOn (convex_Icc 0 _) hg (mem_rightTrim_iff.2
      ⟨left_mem_Icc.2 hL.le, dist p q, right_mem_Icc.2 hL.le, hL⟩),
    hasLeftDerivAt_of_isGConvexOn (convex_Icc 0 _) hg (mem_leftTrim_iff.2
      ⟨right_mem_Icc.2 hL.le, 0, left_mem_Icc.2 hL.le, hL⟩)⟩

omit [MeasurableSpace Q] [BorelSpace Q] in
private lemma tendsto_slope_zero_rightDeriv {p q : Q} (hpq : p ≠ q) (y : Q) {ts : ℕ → ℝ}
    (ht : Tendsto ts atTop (𝓝[>] 0)) :
    Tendsto (fun n ↦ (dist y (catZeroUnitGeodesic p q (ts n)) - dist y p) / ts n) atTop
      (𝓝 (rightDeriv (fun t ↦ dist y (catZeroUnitGeodesic p q t)) 0)) := by
  have h := hasDerivWithinAt_iff_tendsto_slope.1
    (hasRightDerivAt_iff.1 (hasDeriv_dist_endpoints hpq y).1.1)
  rw [sdiff_singleton_eq_self self_notMem_Ioi] at h
  exact (h.comp ht).congr fun _ ↦ by simp [slope_def_field, catZeroUnitGeodesic_zero]

/-- Measurability of $A(p, q, \eta)$ in a $\mathrm{CAT}(0)$ Borel metric space. -/
theorem measurableSet_bowtieComplement (p q : Q) (η : ℝ) :
    MeasurableSet (bowtieComplement p q η) := by
  by_cases hpq : p = q
  · subst hpq
    have hc (y : Q) : (fun t ↦ dist y (catZeroUnitGeodesic p p t)) = fun _ ↦ dist y p :=
      funext fun _ ↦ by simp [catZeroUnitGeodesic_def]
    rw [show bowtieComplement p p η = {y : Q | (0 : ℝ) ≤ 1 - η ^ 2} by ext y; simp [
      mem_bowtieComplement_iff, hc,
      (hasRightDerivAt_iff.2 (hasDerivAt_const 0 (dist y p)).hasDerivWithinAt).rightDeriv_eq,
      (hasLeftDerivAt_iff.2 (hasDerivAt_const 0 (dist y p)).hasDerivWithinAt).leftDeriv_eq]]
    by_cases h0 : (0 : ℝ) ≤ 1 - η ^ 2 <;> simp [h0]
  · set L := dist p q; have hL := dist_pos.2 hpq; let ts : ℕ → ℝ := fun n ↦ L / (n + 2 : ℝ)
    have ht0 : Tendsto ts atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hm (z₁ z₂ : Q) (n : ℕ) : Measurable fun y : Q ↦ (dist y z₁ - dist y z₂) / ts n := by
      fun_prop
    have hR := measurable_of_tendsto_metrizable (fun n ↦ hm _ _ n) (tendsto_pi_nhds.2 fun y ↦
      tendsto_slope_zero_rightDeriv hpq y (tendsto_nhdsWithin_iff.2
        ⟨ht0, .of_forall fun _ ↦ div_pos hL (by positivity)⟩))
    have hLm := measurable_of_tendsto_metrizable (fun n ↦ hm _ _ n) (tendsto_pi_nhds.2 fun y ↦ by
      have h := hasDerivWithinAt_iff_tendsto_slope.1
        (hasLeftDerivAt_iff.1 (hasDeriv_dist_endpoints hpq y).2.1)
      rw [sdiff_singleton_eq_self self_notMem_Iio] at h
      exact (h.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.sub ht0,
        .of_forall fun _ ↦ sub_lt_self L (div_pos hL (by positivity))⟩)).congr fun n ↦ by
          simp only [Function.comp_def, slope_def_field]
          rw [show L - ts n - L = -ts n by ring, div_neg, ← neg_div, neg_sub])
    exact (show bowtieComplement p q η = (fun y : Q ↦ max (rightDeriv (fun t ↦
        dist y (catZeroUnitGeodesic p q t)) 0 ^ 2) (leftDeriv (fun t ↦
        dist y (catZeroUnitGeodesic p q t)) L ^ 2)) ⁻¹' Iic (1 - η ^ 2) by
      ext y; rw [mem_bowtieComplement_iff, dist_comm q p]; rfl) ▸
      ((hR.pow_const 2).max (hLm.pow_const 2)) measurableSet_Iic

omit [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q] in
private lemma half_dist_le_max (p q y : Q) : dist p q / 2 ≤ max (dist y p) (dist y q) := by
  have ht := dist_triangle p y q; rw [dist_comm p y] at ht
  linarith [le_max_left (dist y p) (dist y q), le_max_right (dist y p) (dist y q)]

private lemma integrable_bowtie_inv_max (hY : AEMeasurable Y P) {m q : Q} (hqm : q ≠ m) (η : ℝ) :
    Integrable (fun ω ↦
      (bowtieComplement m q η).indicator (fun y ↦ (max (dist y m) (dist y q))⁻¹) (Y ω)) P :=
  Integrable.of_bound ((((by fun_prop : Measurable fun y : Q ↦ (max (dist y m)
    (dist y q))⁻¹).indicator (measurableSet_bowtieComplement m q η)).comp_aemeasurable
    hY).aestronglyMeasurable) (dist m q / 2)⁻¹ (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _)]
      exact indicator_le' (fun _ _ ↦ inv_anti₀ (half_pos (dist_pos.2 hqm.symm))
        (half_dist_le_max m q _)) (fun _ _ ↦ by positivity) _)

/-- Theorem `thm:near:median`: for a Fréchet median $m$ in a $\mathrm{CAT}(0)$ metric space and
$q \ne m$,
$$\mathbb{E}[d(Y, q) - d(Y, m)] \ge \frac{1}{2} \eta^2 d(q, m)^2 \,
\mathbb{E}[\max(d(Y, m), d(Y, q))^{-1} \mathbf{1}_{A(m, q, \eta)}(Y)].$$ -/
theorem varFunctional_id_ge_bowtieComplement (hY : AEMeasurable Y P) {o m : Q}
    (hm : IsTransformedFrechetMean id P Y o m) (q : Q) (hqm : q ≠ m) (η : ℝ) :
    (1 / 2 : ℝ) * η ^ 2 * dist q m ^ 2 * ∫ ω, (bowtieComplement m q η).indicator
        (fun y ↦ (max (dist y m) (dist y q))⁻¹) (Y ω) ∂P ≤ varFunctional id P Y m q := by
  set L := dist m q; have hL := dist_pos.2 hqm.symm; set γ := catZeroUnitGeodesic m q
  have hint_z := (isTransformedFrechetMean_iff.1 hm).1; let ts : ℕ → ℝ := fun n ↦ L / (n + 1 : ℝ)
  let F (n : ℕ) (ω : Ω) := (dist (Y ω) (γ (ts n)) - dist (Y ω) m) / ts n
  let R (ω : Ω) := rightDeriv (fun t ↦ dist (Y ω) (γ t)) 0
  have hR_lim ω : Tendsto (fun n ↦ F n ω) atTop (𝓝 (R ω)) := tendsto_slope_zero_rightDeriv
    hqm.symm (Y ω) (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds),
      .of_forall fun _ ↦ div_pos hL (by positivity)⟩)
  have hF_m n : AEStronglyMeasurable (F n) P := ((by fun_prop : Measurable fun y : Q ↦
    (dist y (γ (ts n)) - dist y m) / ts n).comp_aemeasurable hY).aestronglyMeasurable
  have hF_bd n ω : ‖F n ω‖ ≤ 1 := by
    have htp : 0 < ts n := div_pos hL (by positivity)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos htp, div_le_one htp, dist_comm _ (γ _), dist_comm _ m]
    exact (abs_dist_sub_le (γ (ts n)) m (Y ω)).trans_eq (by
      rw [dist_comm, dist_catZeroUnitGeodesic_left ⟨htp.le, div_le_self hL.le (by linarith)⟩])
  have hint_R : Integrable R P := Integrable.mono' (integrable_const 1)
    (aestronglyMeasurable_of_tendsto_ae atTop hF_m (ae_of_all P hR_lim))
    (ae_of_all P fun ω ↦ le_of_tendsto (hR_lim ω).norm (.of_forall fun n ↦ hF_bd n ω))
  have hR_nn : 0 ≤ ∫ ω, R ω ∂P := ge_of_tendsto (tendsto_integral_of_dominated_convergence
    (fun _ ↦ 1) hF_m (integrable_const 1) (fun n ↦ ae_of_all P (hF_bd n)) (ae_of_all P hR_lim))
    (.of_forall fun n ↦ by
      rw [show ∫ ω, F n ω ∂P = varFunctional id P Y m (γ (ts n)) / ts n by
        simp only [F, varFunctional_def, id_eq, div_eq_inv_mul, integral_const_mul]]
      exact div_nonneg ((isTransformedFrechetMean_iff_zero_le hint_z).1 hm _) (by positivity))
  let g (ω : Ω) := (bowtieComplement m q η).indicator (fun y ↦ (max (dist y m) (dist y q))⁻¹) (Y ω)
  have hm_int := integral_mono ((hint_R.const_mul L).add
    ((integrable_bowtie_inv_max hY hqm η).const_mul ((1 / 2 : ℝ) * L ^ 2 * η ^ 2)))
    (((hint_z q).sub (hint_z m)).congr (ae_of_all P fun _ ↦ by dsimp [id]; ring) :
      Integrable (fun ω ↦ dist (Y ω) q - dist (Y ω) m) P) fun ω ↦ by
      have hst := semitaylor_median_of_pos (convex_Icc 0 L) (isGConvexOn_dist_geodesic
        (isUnitSpeedGeodesicOn_catZeroUnitGeodesic m q) (Y ω)) (left_mem_Icc.2 hL.le)
        (right_mem_Icc.2 hL.le) hL
      rw [catZeroUnitGeodesic_zero, catZeroUnitGeodesic_dist] at hst
      have hden := (half_pos hL).trans_le (half_dist_le_max m q (Y ω))
      have hd := hasDeriv_dist_endpoints hqm.symm (Y ω)
      have hη_le : (1 / 2 : ℝ) * L ^ 2 * η ^ 2 * g ω ≤ (1 / 2 : ℝ) * L ^ 2 *
          (1 - max (R ω ^ 2) (leftDeriv (fun t ↦ dist (Y ω) (γ t)) L ^ 2)) /
            max (dist (Y ω) m) (dist (Y ω) q) := by
        rw [mul_div_assoc, mul_assoc ((1 / 2 : ℝ) * L ^ 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hmem : Y ω ∈ bowtieComplement m q η
        · simp only [g, indicator_of_mem hmem]; rw [mem_bowtieComplement_iff, dist_comm q m] at hmem
          rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_right (by linarith) hden.le
        · simp only [g, indicator_of_notMem hmem, mul_zero]; exact div_nonneg (by
            linarith [max_le ((sq_le_one_iff_abs_le_one _).2 hd.1.2)
              ((sq_le_one_iff_abs_le_one _).2 hd.2.2)]) hden.le
      dsimp only [Pi.add_apply]; linarith
  change ∫ ω, L * R ω + (1 / 2 : ℝ) * L ^ 2 * η ^ 2 * g ω ∂P ≤ _ at hm_int
  rw [integral_add (hint_R.const_mul L) ((integrable_bowtie_inv_max hY hqm η).const_mul _),
    integral_const_mul, integral_const_mul] at hm_int
  rw [varFunctional_def, dist_comm q m]; simp only [id_eq] at hm_int ⊢
  linarith [mul_nonneg hL.le hR_nn]

/-- Quantitative median variance lower bound on any measurable set $S \subseteq \Omega$ mapped
into $A(m, q, \eta)$ with bounded distance to $m$ and $q$. -/
lemma varFunctional_id_ge_of_set (hY : AEMeasurable Y P) {o m : Q}
    (hm : m ∈ frechetMedians P Y o) {q : Q} (hqm : q ≠ m) {η M : ℝ} {S : Set Ω}
    (hS : NullMeasurableSet S P)
    (hdom : ∀ ω ∈ S, Y ω ∈ bowtieComplement m q η ∧ max (dist (Y ω) m) (dist (Y ω) q) ≤ M) :
    (1 / 2 : ℝ) * η ^ 2 * dist q m ^ 2 * M⁻¹ * P.real S ≤ varFunctional id P Y m q := by
  have hg := integrable_bowtie_inv_max hY hqm η
  have hle : M⁻¹ * P.real S ≤ ∫ ω,
      (bowtieComplement m q η).indicator (fun y ↦ (max (dist y m) (dist y q))⁻¹) (Y ω) ∂P := by
    rw [show M⁻¹ * P.real S = ∫ _ in S, M⁻¹ ∂P by rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine (setIntegral_mono_on₀ (integrableOn_const (hs := measure_ne_top P S)) hg.integrableOn
      hS fun ω hω ↦ ?_).trans (setIntegral_le_integral hg (ae_of_all P fun ω ↦
        indicator_nonneg (fun _ _ ↦ by positivity) (Y ω)))
    rw [indicator_of_mem (hdom ω hω).1]
    exact inv_anti₀ ((half_pos (dist_pos.2 hqm.symm)).trans_le (half_dist_le_max m q _))
      (hdom ω hω).2
  exact ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq' (by ring)).trans
    (varFunctional_id_ge_bowtieComplement hY (mem_frechetMedians_iff.1 hm) q hqm η)

omit [TauCeti.IsCATZeroSpace Q] in
private lemma integrable_dist_sub_const (hY : AEMeasurable Y P) (o q : Q) :
    Integrable (fun ω ↦ dist (Y ω) q - dist (Y ω) o) P :=
  Integrable.of_bound ((by fun_prop : Measurable fun y : Q ↦ dist y q - dist y o).comp_aemeasurable
    hY).aestronglyMeasurable (dist q o) (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, dist_comm _ q, dist_comm _ o]; exact abs_dist_sub_le q o (Y ω))

end BowtieAndTheorem

/-! ### Hilbert space formulas (`rem:near:median` (i)) -/

section HilbertBowtie

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sq_inner_le_norm_sq {v : H} (hv : ‖v‖ = 1) (y : H) : ⟪y, v⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 := by
  have h := abs_real_inner_le_norm y v; rw [hv, mul_one] at h
  nlinarith [abs_nonneg ⟪y, v⟫_ℝ, norm_nonneg y, sq_abs ⟪y, v⟫_ℝ]

/-- Remark `rem:near:median` (i): $d(y, t v) = \sqrt{(t - \langle y, v\rangle)^2 + h^2}$. -/
theorem dist_smul_unit_eq_inClassG {v : H} (hv : ‖v‖ = 1) (y : H) (t : ℝ) :
    dist y (t • v) = inClassG ⟪y, v⟫_ℝ (Real.sqrt (‖y‖ ^ 2 - ⟪y, v⟫_ℝ ^ 2)) t := by
  rw [inClassG_def, Real.sq_sqrt (sub_nonneg.2 (sq_inner_le_norm_sq hv y)), dist_eq_norm,
    ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv, mul_one,
    sq_abs, real_inner_smul_right]; congr 1; ring

private lemma hasDerivAt_dist_smul_unit {v : H} (hv : ‖v‖ = 1) {y : H} {t : ℝ} (hy : y ≠ t • v) :
    HasDerivAt (fun s ↦ dist y (s • v)) ((t - ⟪y, v⟫_ℝ) / dist y (t • v)) t := by
  have hpos := dist_pos.2 hy; rw [dist_smul_unit_eq_inClassG hv y t] at hpos
  rw [show (fun s ↦ dist y (s • v)) = inClassG ⟪y, v⟫_ℝ (Real.sqrt (‖y‖ ^ 2 - ⟪y, v⟫_ℝ ^ 2)) from
    funext (dist_smul_unit_eq_inClassG hv y)]
  exact (dist_smul_unit_eq_inClassG hv y t) ▸ hasDerivAt_inClassG hpos

/-- Remark `rem:near:median` (i):
$\partial_+ d(y, \gamma(\cdot))(t)^2 \le 1 - \eta^2 \iff \eta d(y, t v) \le h$. -/
theorem rightDeriv_dist_smul_unit_sq_le_iff {v : H} (hv : ‖v‖ = 1) {y : H} {t η : ℝ}
    (hη : 0 ≤ η) (hy : y ≠ t • v) :
    rightDeriv (fun s ↦ dist y (s • v)) t ^ 2 ≤ 1 - η ^ 2 ↔
      η * dist y (t • v) ≤ Real.sqrt (‖y‖ ^ 2 - ⟪y, v⟫_ℝ ^ 2) := by
  have hd : dist y (t • v) ^ 2 = (t - ⟪y, v⟫_ℝ) ^ 2 + Real.sqrt (‖y‖ ^ 2 - ⟪y, v⟫_ℝ ^ 2) ^ 2 := by
    rw [dist_smul_unit_eq_inClassG hv y t, inClassG_def, Real.sq_sqrt (by positivity)]
  have hden : 0 < (t - ⟪y, v⟫_ℝ) ^ 2 + Real.sqrt (‖y‖ ^ 2 - ⟪y, v⟫_ℝ ^ 2) ^ 2 :=
    hd ▸ sq_pos_of_pos (dist_pos.2 hy)
  rw [(hasRightDerivAt_iff.2 (hasDerivAt_dist_smul_unit hv hy).hasDerivWithinAt).rightDeriv_eq,
    div_pow, le_sub_iff_add_le, ← sq_le_sq₀ (mul_nonneg hη dist_nonneg) (Real.sqrt_nonneg _),
    mul_pow, hd, div_add' _ _ _ hden.ne', div_le_one hden]; constructor <;> intro h <;> linarith

/-- Remark `rem:near:median` (i):
$\partial_+ d(y, \gamma(\cdot))(t)^2 \le 1 - \eta^2 \iff
(t - t_0)^2 \le \frac{1 - \eta^2}{\eta^2} h^2$. -/
theorem rightDeriv_dist_smul_unit_sq_le_iff_sub_sq {v : H} (hv : ‖v‖ = 1) {y : H} {t η : ℝ}
    (hη : 0 < η) (hy : y ≠ t • v) :
    rightDeriv (fun s ↦ dist y (s • v)) t ^ 2 ≤ 1 - η ^ 2 ↔
      (t - ⟪y, v⟫_ℝ) ^ 2 ≤ ((1 - η ^ 2) / η ^ 2) * (‖y‖ ^ 2 - ⟪y, v⟫_ℝ ^ 2) := by
  rw [rightDeriv_dist_smul_unit_sq_le_iff hv hη.le hy,
    ← sq_le_sq₀ (mul_nonneg hη.le dist_nonneg) (Real.sqrt_nonneg _), mul_pow,
    dist_smul_unit_eq_inClassG hv y t, inClassG_def, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (sub_nonneg.2 (sq_inner_le_norm_sq hv y))]
  field_simp [(sq_pos_of_pos hη).ne']; constructor <;> intro h <;> nlinarith

/-- Characterization of `bowtieComplement (0 : H) q η` for $q \ne 0$ and $\eta > 0$. -/
theorem mem_bowtieComplement_zero_iff_inner {q y : H} (hq : q ≠ 0) {η : ℝ} (hη : 0 < η) :
    y ∈ bowtieComplement (0 : H) q η ↔
      η ^ 2 * max (‖y‖ ^ 2) (‖y - q‖ ^ 2) ≤ ‖y‖ ^ 2 - ⟪y, ‖q‖⁻¹ • q⟫_ℝ ^ 2 := by
  set L := ‖q‖; have hL := norm_pos_iff.2 hq; set v : H := L⁻¹ • q
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hq
  have hq_eq : q = L • v := by dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hseg : TauCeti.IsGeodesicSegment (fun u ↦ (u * L) • v) (0 : H) q :=
    ⟨by simp, by simp [← hq_eq], fun u₁ _ u₂ _ ↦ by rw [dist_eq_norm, ← sub_smul, norm_smul,
      Real.norm_eq_abs, hv, mul_one, dist_zero_left, ← sub_mul, abs_mul, abs_of_pos hL]⟩
  obtain ⟨hr_eq, hl_eq⟩ := right_left_deriv_eq_of_eqOn hL
    (f := fun s ↦ dist y (catZeroUnitGeodesic (0 : H) q s)) (g := fun s ↦ dist y (s • v))
    fun s hs ↦ by dsimp only; rw [catZeroUnitGeodesic_def, dist_zero_left,
      ← hseg.eq_catZeroGeodesic ⟨div_nonneg hs.1 hL.le, (div_le_one hL).2 hs.2⟩,
      div_mul_cancel₀ _ hL.ne']
  rw [mem_bowtieComplement_iff, dist_zero_right, hr_eq, hl_eq]
  by_cases hy0 : y = 0
  · subst hy0; have hr1 : rightDeriv (fun s ↦ dist (0 : H) (s • v)) 0 = 1 :=
      (right_left_deriv_eq_of_eqOn hL (g := id) fun s hs ↦ by
        simp [dist_zero_left, norm_smul, hv, abs_of_nonneg hs.1]).1.trans
        (hasRightDerivAt_iff.2 (hasDerivAt_id 0).hasDerivWithinAt).rightDeriv_eq
    exact iff_of_false (fun h ↦ by nlinarith [hr1, (max_le_iff.1 h).1, sq_pos_of_pos hη])
      fun h ↦ by simp at h; nlinarith [mul_pos (sq_pos_of_pos hη) (sq_pos_of_pos hL)]
  by_cases hyq : y = q
  · subst hyq; have hl1 : leftDeriv (fun s ↦ dist y (s • v)) L = -1 :=
      (right_left_deriv_eq_of_eqOn hL (g := fun s ↦ L - s) fun s hs ↦ by
        rw [hq_eq, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hv, mul_one,
          abs_of_nonneg (sub_nonneg.2 hs.2)]).2.trans (hasLeftDerivAt_iff.2
            (((hasDerivAt_const L L).sub (hasDerivAt_id L)).congr_deriv
              (by ring)).hasDerivWithinAt).leftDeriv_eq
    have hyv : ⟪y, v⟫_ℝ = L := by nth_rw 1 [hq_eq]; simp [real_inner_smul_left, hv]
    exact iff_of_false (fun h ↦ by nlinarith [(max_le_iff.1 h).2, hl1, sq_pos_of_pos hη])
      fun h ↦ by rw [hyv, sub_self, norm_zero, zero_pow two_ne_zero, max_eq_left (sq_nonneg ‖y‖)]
                   at h; nlinarith [mul_pos (sq_pos_of_pos hη) (sq_pos_of_pos hL)]
  have hd := hasDerivAt_dist_smul_unit hv (hq_eq ▸ hyq)
  rw [max_le_iff, rightDeriv_dist_smul_unit_sq_le_iff hv hη.le (by simpa using hy0),
    (hasLeftDerivAt_iff.2 hd.hasDerivWithinAt).leftDeriv_eq,
    ← (hasRightDerivAt_iff.2 hd.hasDerivWithinAt).rightDeriv_eq,
    rightDeriv_dist_smul_unit_sq_le_iff hv hη.le (hq_eq ▸ hyq), zero_smul, dist_zero_right,
    ← hq_eq, dist_eq_norm, ← sq_le_sq₀ (mul_nonneg hη.le (norm_nonneg y)) (Real.sqrt_nonneg _),
    ← sq_le_sq₀ (mul_nonneg hη.le (norm_nonneg _)) (Real.sqrt_nonneg _), mul_pow, mul_pow,
    Real.sq_sqrt (sub_nonneg.2 (sq_inner_le_norm_sq hv y)), mul_max_of_nonneg _ _ (sq_nonneg η),
    max_le_iff]

/-- Remark `rem:near:median` (i), $\eta = \sqrt{2}/2$:
$y \in A(\gamma(0), \gamma(t), \sqrt{2}/2) \iff \max(|t - t_0|, |t_0|) \le h$. -/
theorem mem_bowtieComplement_smul_sqrt_two_div_two_iff {v : H} (hv : ‖v‖ = 1) (y : H)
    {t : ℝ} (ht : t ≠ 0) :
    y ∈ bowtieComplement (0 • v) (t • v) (Real.sqrt 2 / 2) ↔
      max |t - ⟪y, v⟫_ℝ| |⟪y, v⟫_ℝ| ≤ Real.sqrt (‖y‖ ^ 2 - ⟪y, v⟫_ℝ ^ 2) := by
  have hq : t • v ≠ 0 := smul_ne_zero ht fun hv0 ↦ by simp [hv0] at hv
  rw [zero_smul, mem_bowtieComplement_zero_iff_inner hq (by positivity)]
  set t₀ := ⟪y, v⟫_ℝ; set h := Real.sqrt (‖y‖ ^ 2 - t₀ ^ 2)
  have hh_sq : h ^ 2 = ‖y‖ ^ 2 - t₀ ^ 2 := Real.sq_sqrt (sub_nonneg.2 (sq_inner_le_norm_sq hv y))
  have hinner_q : ⟪y, ‖t • v‖⁻¹ • (t • v)⟫_ℝ ^ 2 = t₀ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, hv, mul_one, smul_smul, real_inner_smul_right, mul_pow,
      mul_pow, inv_pow, sq_abs, inv_mul_cancel₀ (pow_ne_zero 2 ht), one_mul]
  rw [show (Real.sqrt 2 / 2) ^ 2 = 1 / 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
    hinner_q, show ‖y‖ ^ 2 = t₀ ^ 2 + h ^ 2 by linarith,
    show ‖y - t • v‖ ^ 2 = (t - t₀) ^ 2 + h ^ 2 by rw [← dist_eq_norm,
      dist_smul_unit_eq_inClassG hv y t, inClassG_def, Real.sq_sqrt (by positivity)],
    add_sub_cancel_left, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), max_le_iff,
    max_le_iff, ← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _),
    ← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, sq_abs, hh_sq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

end HilbertBowtie

/-! ### CAT(0) First Variational Formula and angle bowtie (`rem:near:median` (ii)) -/

section FirstVariationalAndAngle

variable {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]

/-- Remark `rem:near:median` (ii), First Variational Formula in any $\mathrm{CAT}(0)$ space
(without local compactness):
$\partial_+ d(y, \gamma_{m \to q}(\cdot))(0) = -\cos \angle_m(q, y)$. -/
theorem rightDeriv_dist_catZeroUnitGeodesic_zero {m q y : Q} (hmq : m ≠ q) (hmy : m ≠ y) :
    rightDeriv (fun t ↦ dist y (catZeroUnitGeodesic m q t)) 0 =
      -Real.cos (Metric.catZeroAngle m q y) := by
  set L := dist m q; have hL := dist_pos.2 hmq; set b := dist m y; have hb := dist_pos.2 hmy
  set α := Metric.catZeroAngle m q y; set γ := catZeroUnitGeodesic m q
  have hsl := hasDerivWithinAt_iff_tendsto_slope.1
    (hasRightDerivAt_iff.1 (hasDeriv_dist_endpoints hmq y).1.1)
  rw [sdiff_singleton_eq_self self_notMem_Ioi] at hsl
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (ge_of_tendsto hsl (eventually_of_mem (Ioo_mem_nhdsGT (lt_min hL hb)) fun t ht ↦ ?_))
  · obtain ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, huv_lt⟩ := exists_lt_of_csInf_lt
      (⟨_, ⟨(1, 1), ⟨⟨zero_lt_one, le_rfl⟩, ⟨zero_lt_one, le_rfl⟩⟩, rfl⟩⟩ :
        ((fun p : ℝ × ℝ ↦ Metric.comparisonAngle m (TauCeti.catZeroGeodesic m q p.1)
          (TauCeti.catZeroGeodesic m y p.2)) '' (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)).Nonempty)
      (by rw [← Metric.catZeroAngle_eq_sInf hmq.symm hmy.symm]; linarith : _ < α + ε)
    set z : Q := TauCeti.catZeroGeodesic m y v
    have hmz := (TauCeti.isGeodesicSegment_catZeroGeodesic m y).dist_source_apply ⟨hv.1.le, hv.2⟩
    have hzy := (TauCeti.isGeodesicSegment_catZeroGeodesic m y).dist_apply_target ⟨hv.1.le, hv.2⟩
    have hmz_p : 0 < dist m z := hmz ▸ mul_pos hv.1 hb
    have hslope_le : ∀ t ∈ Ioo 0 (u * L), rightDeriv (fun s ↦ dist y (γ s)) 0 ≤
        (t + 2 * dist m z * (-Real.cos α + ε)) / (dist z (γ t) + dist z m) := fun t ht ↦ by
      have htL : t < L := ht.2.trans_le (mul_le_of_le_one_left hL.le hu.2)
      have hcs : rightDeriv (fun s ↦ dist y (γ s)) 0 ≤ (dist y (γ t) - dist y m) / t :=
        le_of_tendsto hsl (eventually_of_mem (Ioo_mem_nhdsGT ht.1) fun s hs ↦ by
          simpa [slope_def_field, catZeroUnitGeodesic_zero] using (convexOn_of_isGConvexOn
            (convex_Icc 0 L) (isGConvexOn_dist_geodesic (isUnitSpeedGeodesicOn_catZeroUnitGeodesic
            m q) y)).secant_mono_aux2 (left_mem_Icc.2 hL.le) ⟨ht.1.le, htL.le⟩ hs.1 hs.2)
      have htri : dist y (γ t) - dist y m ≤ dist z (γ t) - dist z m := by
        have : dist y m = dist y z + dist z m := by
          rw [dist_comm y m, dist_comm y z, dist_comm z m, hzy, hmz]; ring
        linarith [dist_triangle y z (γ t)]
      have hs_m : t / L ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht.1 hL, (div_le_one hL).2 htL.le⟩
      have hang_lo : α ≤ Metric.comparisonAngle m (γ t) z := by
        rw [show γ t = TauCeti.catZeroGeodesic m q (t / L) from catZeroUnitGeodesic_def m q t]
        exact Metric.catZeroAngle_le_comparisonAngle_apply hmq.symm hmy.symm hs_m hv
      have hang_hi : Metric.comparisonAngle m (γ t) z ≤
          Metric.comparisonAngle m (TauCeti.catZeroGeodesic m q u) z := by
        rw [show γ t = TauCeti.catZeroGeodesic m q (t / L) from catZeroUnitGeodesic_def m q t]
        exact Metric.comparisonAngle_mono_of_isCATZeroSpace hmq.symm hmy.symm
          (TauCeti.isGeodesicSegment_catZeroGeodesic m q)
          (TauCeti.isGeodesicSegment_catZeroGeodesic m y) hs_m hu hv hv ((div_le_iff₀ hL).2 ht.2.le)
          le_rfl
      have hcos := Real.lipschitzWith_cos.dist_le_mul (Metric.comparisonAngle m (γ t) z) α
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
        abs_of_nonneg (sub_nonneg.2 hang_lo)] at hcos
      have hloc := Metric.dist_sq_eq_of_comparisonAngle m (γ t) z
      rw [dist_catZeroUnitGeodesic_left ⟨ht.1.le, htL.le⟩, dist_comm (γ t) z] at hloc
      refine hcs.trans ((div_le_div_of_nonneg_right htri ht.1.le).trans ?_)
      rw [div_le_iff₀ ht.1, div_mul_eq_mul_div,
        le_div_iff₀ (by rw [dist_comm z m]; linarith [dist_nonneg (x := z) (y := γ t)]),
        show (dist z (γ t) - dist z m) * (dist z (γ t) + dist z m) =
          t ^ 2 - 2 * t * dist m z * Real.cos (Metric.comparisonAngle m (γ t) z) by
            rw [dist_comm z m]; linarith]
      nlinarith [mul_le_mul_of_nonneg_left (show -Real.cos (Metric.comparisonAngle m (γ t) z) ≤
        -Real.cos α + ε by dsimp only at huv_lt; linarith [(abs_le.1 hcos).1, hang_hi, huv_lt])
        (mul_nonneg (mul_nonneg zero_le_two ht.1.le) hmz_p.le)]
    have htend_z : Tendsto (fun t ↦ dist z (γ t)) (𝓝[>] 0) (𝓝 (dist z m)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by
        have hc : Continuous fun t : ℝ ↦ dist z (TauCeti.catZeroGeodesic m q (t / L)) :=
          continuous_const.dist (TauCeti.continuous_catZeroGeodesic.comp
            (continuous_const.prodMk (continuous_const.prodMk (continuous_id.div_const L))))
        simpa [γ, catZeroUnitGeodesic_def, TauCeti.catZeroGeodesic_zero] using hc.tendsto 0)
    have hdiv := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      (tendsto_id.add (tendsto_const_nhds (x := 2 * dist m z * (-Real.cos α + ε))))).div
      (htend_z.add (tendsto_const_nhds (x := dist z m))) (by rw [dist_comm z m]; positivity)
    rw [show (0 + 2 * dist m z * (-Real.cos α + ε)) / (dist z m + dist z m) = -Real.cos α + ε by
      rw [dist_comm z m]; field_simp [hmz_p.ne']; ring] at hdiv
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hdiv
      (eventually_of_mem (Ioo_mem_nhdsGT (mul_pos hu.1 hL)) hslope_le)
  · have htL := ht.2.trans_le (min_le_left _ _); have htb := ht.2.trans_le (min_le_right _ _)
    have hcos_le := Real.strictAntiOn_cos.antitoneOn (Metric.catZeroAngle_mem_Icc m q y)
      (Metric.comparisonAngle_mem_Icc m (γ t) y) (by
        simpa only [γ, catZeroUnitGeodesic_def, TauCeti.catZeroGeodesic_one] using
          Metric.catZeroAngle_le_comparisonAngle_apply hmq.symm hmy.symm
            ⟨div_pos ht.1 hL, (div_le_one hL).2 htL.le⟩ ⟨zero_lt_one, le_rfl⟩)
    have hloc := Metric.dist_sq_eq_of_comparisonAngle m (γ t) y
    rw [dist_catZeroUnitGeodesic_left ⟨ht.1.le, htL.le⟩, dist_comm (γ t) y] at hloc
    rw [slope_def_field, sub_zero, catZeroUnitGeodesic_zero, dist_comm y m, le_div_iff₀ ht.1]
    nlinarith [htb, ht.1, Real.cos_le_one α, mul_le_mul_of_nonneg_left (Real.cos_sq_le_one α)
      (sq_nonneg t), dist_nonneg (x := y) (y := γ t),
      mul_le_mul_of_nonneg_left hcos_le (mul_nonneg (mul_nonneg zero_le_two ht.1.le) hb.le)]

/-- Left-hand endpoint version of the First Variational Formula at $q$. -/
theorem leftDeriv_dist_catZeroUnitGeodesic_dist {m q y : Q} (hmq : m ≠ q) (hqy : q ≠ y) :
    leftDeriv (fun t ↦ dist y (catZeroUnitGeodesic m q t)) (dist q m) =
      Real.cos (Metric.catZeroAngle q m y) := by
  set L := dist q m; have hL := dist_pos.2 hmq.symm
  have hseg : TauCeti.IsGeodesicSegment (fun u ↦ TauCeti.catZeroGeodesic q m (1 - u)) m q :=
    ⟨by simp, by simp, fun u₁ hu₁ u₂ hu₂ ↦ by
      rw [(TauCeti.isGeodesicSegment_catZeroGeodesic q m).dist_eq (1 - u₁) ⟨sub_nonneg.2 hu₁.2,
        by linarith [hu₁.1]⟩ (1 - u₂) ⟨sub_nonneg.2 hu₂.2, by linarith [hu₂.1]⟩,
        show (1 - u₁) - (1 - u₂) = -(u₁ - u₂) by ring, abs_neg, dist_comm q m]⟩
  have hr : HasDerivWithinAt (fun t ↦ dist y (catZeroUnitGeodesic q m t))
      (-Real.cos (Metric.catZeroAngle q m y)) (Ioi 0) (L - L) := by
    rw [sub_self, ← rightDeriv_dist_catZeroUnitGeodesic_zero hmq.symm hqy]
    exact hasRightDerivAt_iff.1 (hasDeriv_dist_endpoints hmq.symm y).1.1
  have hsub : HasDerivWithinAt (fun t : ℝ ↦ L - t) (-1) (Iio L) L :=
    ((hasDerivWithinAt_const L (Iio L) L).sub (hasDerivWithinAt_id L (Iio L))).congr_deriv (by ring)
  exact (hasLeftDerivAt_iff.2 (((hr.comp L hsub fun t ht ↦ mem_Ioi.2 (sub_pos.2 ht)).congr_deriv
    (by ring)).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhdsLT hL) fun t ht ↦ by
      change dist y (catZeroUnitGeodesic m q t) = dist y (catZeroUnitGeodesic q m (L - t))
      rw [catZeroUnitGeodesic_def, catZeroUnitGeodesic_def, ← dist_comm q m,
        ← hseg.eq_catZeroGeodesic ⟨div_nonneg ht.1.le hL.le, (div_le_one hL).2 ht.2.le⟩,
        sub_div, div_self hL.ne']) (by
      change dist y (catZeroUnitGeodesic m q L) = dist y (catZeroUnitGeodesic q m (L - L))
      rw [sub_self, catZeroUnitGeodesic_zero, show L = dist m q from dist_comm q m,
        catZeroUnitGeodesic_dist]))).leftDeriv_eq

/-- Remark `rem:near:median` (ii), angle interpretation of the bowtie complement:
$y \in A(m, q, \eta) \iff \eta \le \sin \angle_m(q, y) \land \eta \le \sin \angle_q(m, y)$. -/
theorem mem_bowtieComplement_iff_sin_catZeroAngle {m q y : Q} (hqm : q ≠ m) (hym : y ≠ m)
    (hyq : y ≠ q) {η : ℝ} (hη : 0 ≤ η) :
    y ∈ bowtieComplement m q η ↔
      η ≤ Real.sin (Metric.catZeroAngle m q y) ∧ η ≤ Real.sin (Metric.catZeroAngle q m y) := by
  have hiff (α : ℝ) (hα : α ∈ Icc 0 Real.pi) : Real.cos α ^ 2 ≤ 1 - η ^ 2 ↔ η ≤ Real.sin α := by
    rw [← sq_le_sq₀ hη (Real.sin_nonneg_of_mem_Icc hα),
      show Real.sin α ^ 2 = 1 - Real.cos α ^ 2 by linarith [Real.sin_sq_add_cos_sq α]]
    constructor <;> intro h <;> linarith
  rw [mem_bowtieComplement_iff, rightDeriv_dist_catZeroUnitGeodesic_zero hqm.symm hym.symm,
    leftDeriv_dist_catZeroUnitGeodesic_dist hqm.symm hyq.symm, neg_sq, max_le_iff,
    hiff _ (Metric.catZeroAngle_mem_Icc m q y), hiff _ (Metric.catZeroAngle_mem_Icc q m y)]

end FirstVariationalAndAngle

end

end Papers.arxiv_2310_13668
