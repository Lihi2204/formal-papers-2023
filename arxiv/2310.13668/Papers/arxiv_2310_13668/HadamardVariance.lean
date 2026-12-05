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
public import Papers.arxiv_2310_13668.Transformations
public import Papers.arxiv_2310_13668.HadamardMeans
import Papers.arxiv_2310_13668.TransformationExamples
import Papers.arxiv_2310_13668.TransformationAsymptotics
import Papers.arxiv_2310_13668.GeneralMetric
import Papers.arxiv_2310_13668.StrongConvexity
import Papers.arxiv_2310_13668.GConvexSecondDeriv
import Papers.arxiv_2310_13668.SemiTaylor
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Variance Inequality and Sturm Characterization in Hadamard Spaces

Formalization of `thm:varinequ` and `prp:vi:hadamard` (Section 5.2, `sec_varineq_hadamard.tex`)
of Christof Schötz, *Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*,
`arXiv:2310.13668v1`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### The variance inequality in Hadamard spaces (`thm:varinequ`) -/

private lemma measurable_dist_pair_had {Q : Type*} [PseudoMetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] (q : Q) : Measurable fun y : Q ↦ dist y q :=
  (continuous_id.dist continuous_const).measurable

section HadamardVarianceInequality

/-- Integrability of $\omega \mapsto \tau'^\oplus(\max(d(Y(\omega), m), d(Y(\omega), q)))$ for
$q \neq m$. -/
lemma integrable_tauRightSecondDeriv_max_dist {Ω Q : Type*} [MeasurableSpace Ω]
    [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Q} (hY : Measurable Y) {τ : ℝ → ℝ} (hτ : IsClassS τ) {m q : Q} (hqm : q ≠ m) :
    Integrable (fun ω ↦ tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q))) P := by
  have hd_pos : 0 < dist q m / 2 := half_pos (dist_pos.2 hqm)
  let f₀ : ℝ → ℝ := fun x ↦ tauRightSecondDeriv τ (max x (dist q m / 2))
  have hf₀_anti : Antitone f₀ := fun x y hxy ↦
    tauRightSecondDeriv_antitoneOn hτ (hd_pos.trans_le (le_max_right _ _))
      (hd_pos.trans_le (le_max_right _ _)) (max_le_max hxy le_rfl)
  have hmeas_max : Measurable (fun ω ↦ max (dist (Y ω) m) (dist (Y ω) q)) :=
    ((measurable_dist_pair_had m).comp hY).max ((measurable_dist_pair_had q).comp hY)
  have hcon : (fun ω ↦ tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q))) =
      fun ω ↦ f₀ (max (dist (Y ω) m) (dist (Y ω) q)) := by
    ext ω
    have htri : dist q m / 2 ≤ max (dist (Y ω) m) (dist (Y ω) q) := by
      have ht := dist_triangle q (Y ω) m
      rw [dist_comm q (Y ω)] at ht
      linarith [le_max_left (dist (Y ω) m) (dist (Y ω) q),
        le_max_right (dist (Y ω) m) (dist (Y ω) q)]
    dsimp only [f₀]
    rw [max_eq_left htri]
  rw [hcon]
  refine Integrable.mono' (integrable_const (tauRightSecondDeriv τ (dist q m / 2)))
    (hf₀_anti.measurable.comp hmeas_max).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  have hnn : 0 ≤ f₀ (max (dist (Y ω) m) (dist (Y ω) q)) :=
    tauRightSecondDeriv_nonneg hτ (hd_pos.trans_le (le_max_right _ _))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact tauRightSecondDeriv_antitoneOn hτ hd_pos (hd_pos.trans_le (le_max_right _ _))
    (le_max_right _ _)

/-- Theorem `thm:varinequ`: variance inequality for $\tau$-Fréchet means in a Hadamard space,
$$\mathbb{E}[\tau(d(Y, q)) - \tau(d(Y, m))] \ge
\frac{1}{2} d(q, m)^2 \mathbb{E}[\tau'^\oplus(\max(d(Y, m), d(Y, q)))].$$
-/
theorem varFunctional_ge_half_dist_sq_integral_tauRightSecondDeriv {Ω Q : Type*} [MeasurableSpace Ω]
    [MetricSpace Q] [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} (hY : Measurable Y)
    {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ) {o m : Q}
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P)
    (hm : IsTransformedFrechetMean τ P Y o m) (q : Q) :
    (1 / 2 : ℝ) * dist q m ^ 2 *
        (∫ ω, tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q)) ∂P) ≤
      varFunctional τ P Y m q := by
  by_cases hqm : q = m
  · subst hqm; simp [varFunctional_def]
  set L : ℝ := dist m q
  have hL_pos : 0 < L := dist_pos.2 (Ne.symm hqm)
  set γ : ℝ → Q := catZeroUnitGeodesic m q
  have hγ_geod : IsUnitSpeedGeodesicOn γ (Icc 0 L) := isUnitSpeedGeodesicOn_catZeroUnitGeodesic m q
  have hconv_I : Convex ℝ (Icc 0 L) := convex_Icc 0 L
  have hint_z (z : Q) : Integrable (fun ω ↦ τ (dist (Y ω) z) - τ (dist (Y ω) o)) P :=
    integrable_tau_dist_sub hY hτ.toIsClassS hint z o
  have hint_m (z : Q) : Integrable (fun ω ↦ τ (dist (Y ω) z) - τ (dist (Y ω) m)) P :=
    ((hint_z z).sub (hint_z m)).congr (ae_of_all P fun ω ↦ by dsimp; ring)
  let tseq : ℕ → ℝ := fun n ↦ L / (n + 1 : ℝ)
  have ht_pos (n : ℕ) : 0 < tseq n := by dsimp [tseq]; positivity
  have ht_le (n : ℕ) : tseq n ≤ L := div_le_self hL_pos.le (by linarith : (1 : ℝ) ≤ n + 1)
  have ht_lim : Tendsto tseq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)),
      Eventually.of_forall ht_pos⟩
  let F : ℕ → Ω → ℝ := fun n ω ↦ (τ (dist (Y ω) (γ (tseq n))) - τ (dist (Y ω) m)) / tseq n
  let R : Ω → ℝ := fun ω ↦ rightDeriv (τ ∘ fun t ↦ dist (Y ω) (γ t)) 0
  have h0_rt : (0 : ℝ) ∈ rightTrim (Icc 0 L) :=
    mem_rightTrim_iff.2 ⟨left_mem_Icc.2 hL_pos.le, L, right_mem_Icc.2 hL_pos.le, hL_pos⟩
  have hR_lim : ∀ ω, Tendsto (fun n ↦ F n ω) atTop (𝓝 (R ω)) := fun ω ↦ by
    have hgc := isGConvexOn_dist_geodesic hγ_geod (Y ω)
    have hdr := hasRightDerivAt_comp_tau hτ.toIsClassS hconv_I hgc h0_rt
    have hsl := hasDerivWithinAt_iff_tendsto_slope.1 (hasRightDerivAt_iff.1 hdr)
    rw [sdiff_singleton_eq_self self_notMem_Ioi, ← hdr.rightDeriv_eq] at hsl
    refine (hsl.comp ht_lim).congr fun n ↦ ?_
    change slope (τ ∘ fun t ↦ dist (Y ω) (γ t)) 0 (tseq n) = F n ω
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, sub_zero]
    simp [F, γ, catZeroUnitGeodesic_zero]
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) P :=
    (((measurable_tau_dist_had hY hτ.toIsClassS (γ (tseq n))).sub
      (measurable_tau_dist_had hY hτ.toIsClassS m)).div_const (tseq n)).aestronglyMeasurable
  have hR_meas : AEStronglyMeasurable R P :=
    aestronglyMeasurable_of_tendsto_ae atTop hF_meas (ae_of_all P hR_lim)
  have hdom : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) m + L / 2)) P := by
    simpa only [add_comm] using
      integrable_tauDeriv_const_had hY hτ.toIsClassS hint (div_nonneg hL_pos.le zero_le_two) m
  have hF_bound (n : ℕ) (ω : Ω) : ‖F n ω‖ ≤ tauDeriv τ (dist (Y ω) m + L / 2) := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (ht_pos n), div_le_iff₀ (ht_pos n)]
    have hcc := abs_sub_le_mul_tauDeriv_midpoint hτ.toIsClassS (x := dist (Y ω) (γ (tseq n)))
      (y := dist (Y ω) m) dist_nonneg dist_nonneg
    have hdist_γ : dist (γ (tseq n)) m = tseq n := by
      have hd := (isUnitSpeedGeodesicOn_iff.1 hγ_geod).2 (tseq n) ⟨(ht_pos n).le, ht_le n⟩
        0 (left_mem_Icc.2 hL_pos.le)
      simpa [γ, catZeroUnitGeodesic_zero, abs_of_pos (ht_pos n)] using hd
    have htri : |dist (Y ω) (γ (tseq n)) - dist (Y ω) m| ≤ tseq n := by
      have h1 := abs_dist_sub_le (γ (tseq n)) m (Y ω)
      rw [dist_comm (γ (tseq n)) (Y ω), dist_comm m (Y ω), hdist_γ] at h1
      exact h1
    have hmid_le : (dist (Y ω) (γ (tseq n)) + dist (Y ω) m) / 2 ≤ dist (Y ω) m + L / 2 := by
      have hdt := dist_triangle (Y ω) m (γ (tseq n))
      rw [dist_comm m (γ (tseq n)), hdist_γ] at hdt
      linarith [ht_le n]
    have h0_mid : 0 ≤ (dist (Y ω) (γ (tseq n)) + dist (Y ω) m) / 2 :=
      div_nonneg (add_nonneg dist_nonneg dist_nonneg) zero_le_two
    have hdm := tauDeriv_monotoneOn hτ.toIsClassS (mem_Ici.2 h0_mid)
      (mem_Ici.2 (add_nonneg dist_nonneg (div_nonneg hL_pos.le zero_le_two))) hmid_le
    have hdn := tauDeriv_nonneg hτ.toIsClassS _ (mem_Ici.2 h0_mid)
    calc |τ (dist (Y ω) (γ (tseq n))) - τ (dist (Y ω) m)|
        ≤ |dist (Y ω) (γ (tseq n)) - dist (Y ω) m| *
            tauDeriv τ ((dist (Y ω) (γ (tseq n)) + dist (Y ω) m) / 2) := hcc
      _ ≤ tseq n * tauDeriv τ (dist (Y ω) m + L / 2) := mul_le_mul htri hdm hdn (ht_pos n).le
      _ = tauDeriv τ (dist (Y ω) m + L / 2) * tseq n := mul_comm _ _
  have hint_R : Integrable R P :=
    Integrable.mono' hdom hR_meas (ae_of_all P fun ω ↦ by
      have hnorm : ∀ n, ‖F n ω‖ ≤ tauDeriv τ (dist (Y ω) m + L / 2) := fun n ↦ hF_bound n ω
      exact le_of_tendsto (hR_lim ω).norm (Eventually.of_forall hnorm))
  have htend_int : Tendsto (fun n ↦ ∫ ω, F n ω ∂P) atTop (𝓝 (∫ ω, R ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ tauDeriv τ (dist (Y ω) m + L / 2))
      hF_meas hdom (fun n ↦ ae_of_all P (hF_bound n)) (ae_of_all P hR_lim)
  have hF_nonneg (n : ℕ) : 0 ≤ ∫ ω, F n ω ∂P := by
    have h0_le := (isTransformedFrechetMean_iff_zero_le hint_z).1 hm (γ (tseq n))
    have hcon : (∫ ω, F n ω ∂P) = varFunctional τ P Y m (γ (tseq n)) / tseq n := by
      simp only [F, varFunctional_def, div_eq_inv_mul, integral_const_mul]
    rw [hcon]
    exact div_nonneg h0_le (ht_pos n).le
  have hR_int_nonneg : 0 ≤ ∫ ω, R ω ∂P :=
    ge_of_tendsto htend_int (Eventually.of_forall hF_nonneg)
  have h2_int : Integrable (fun ω ↦ tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q))) P :=
    integrable_tauRightSecondDeriv_max_dist hY hτ.toIsClassS hqm
  have hL_eq : γ L = q := by dsimp [γ, L]; exact catZeroUnitGeodesic_dist m q
  have h0_eq : γ 0 = m := catZeroUnitGeodesic_zero m q
  have hpt : ∀ ω, L * R ω + (1 / 2 : ℝ) * L ^ 2 *
      tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q)) ≤
      τ (dist (Y ω) q) - τ (dist (Y ω) m) := fun ω ↦ by
    have hgc := isGConvexOn_dist_geodesic hγ_geod (Y ω)
    have hst := semitaylor_tran hτ.toIsClassS hconv_I hgc h0_rt (right_mem_Icc.2 hL_pos.le)
      hL_pos.ne'
    dsimp only [Function.comp_apply] at hst
    dsimp only [R]
    rw [h0_eq, hL_eq] at hst
    exact hst
  have hint_lhs : Integrable (fun ω ↦ L * R ω + (1 / 2 : ℝ) * L ^ 2 *
      tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q))) P :=
    (hint_R.const_mul L).add (h2_int.const_mul ((1 / 2 : ℝ) * L ^ 2))
  have hm_int := integral_mono hint_lhs (hint_m q) hpt
  rw [integral_add (hint_R.const_mul L) (h2_int.const_mul ((1 / 2 : ℝ) * L ^ 2)),
    integral_const_mul, integral_const_mul] at hm_int
  have hL_comm : L = dist q m := dist_comm m q
  rw [← hL_comm]
  have hLR : 0 ≤ L * ∫ ω, R ω ∂P := mul_nonneg hL_pos.le hR_int_nonneg
  rw [varFunctional_def]
  linarith

end HadamardVarianceInequality

/-! ### Sturm's characterization of Hadamard spaces (`prp:vi:hadamard`) -/

section SturmCharacterization

/-- Quadratic variance inequality in a Hadamard space (`IsHadamardCN`) assuming only
$\mathbb{E}[d(Y, o)] < \infty$. -/
theorem variance_inequality_sq_of_isHadamardCN {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] (hQ : IsHadamardCN Q)
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} (hY : Measurable Y)
    {o : Q} (hint : Integrable (fun ω ↦ dist (Y ω) o) P) :
    (∃! m : Q, m ∈ frechetMeans P Y o) ∧
      ∀ m ∈ frechetMeans P Y o, ∀ q : Q,
        dist q m ^ 2 ≤ varFunctional (fun x ↦ x ^ 2) P Y m q := by
  obtain ⟨hcomp, ⟨hcat⟩⟩ := isHadamardCN_iff_nonempty_isCATZeroSpace.1 hQ
  let τ : ℝ → ℝ := fun x ↦ x ^ 2
  have hτ : IsClassS0Plus τ := by
    simpa [τ, Real.rpow_two] using isClassS0Plus_rpow (by norm_num : (2 : ℝ) ∈ Icc 1 2)
  have hd_tau : ∀ x : ℝ, 0 ≤ x → tauDeriv τ x = 2 * x := fun x hx ↦ by
    rcases hx.eq_or_lt with rfl | hxp
    · have hcont : ContinuousOn (tauDeriv τ) (Ici 0) :=
        continuousOn_tauDeriv_of_isClassS hτ.toIsClassS
      have htend : Tendsto (fun u : ℝ ↦ 2 * u) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun u : ℝ ↦ 2 * u) := continuous_const.mul continuous_id
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have htr : Tendsto (tauDeriv τ) (𝓝[>] 0) (𝓝 (tauDeriv τ 0)) :=
        (hcont 0 (mem_Ici.2 le_rfl)).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have htr' : Tendsto (fun u : ℝ ↦ 2 * u) (𝓝[>] 0) (𝓝 (tauDeriv τ 0)) :=
        htr.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ by
          rw [tauDeriv_of_pos hu]; dsimp [τ]; simp)
      rw [mul_zero]
      exact tendsto_nhds_unique htr' htend
    · rw [tauDeriv_of_pos hxp]; dsimp [τ]; simp
  have hint_τ : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P := by
    have heq : (fun ω ↦ tauDeriv τ (dist (Y ω) o)) = fun ω ↦ 2 * dist (Y ω) o := by
      ext ω; exact hd_tau (dist (Y ω) o) dist_nonneg
    rw [heq]; exact hint.const_mul 2
  have h2d : ∀ x : ℝ, 0 < x → tauRightSecondDeriv τ x = 2 := fun x hx ↦ by
    have hev : tauDeriv τ =ᶠ[𝓝[>] x] fun u ↦ 2 * u :=
      eventually_nhdsWithin_of_forall fun u hu ↦ hd_tau u (hx.trans hu).le
    have hderiv : HasDerivWithinAt (fun u : ℝ ↦ 2 * u) 2 (Ioi x) x := by
      simpa using ((hasDerivWithinAt_id x (Ioi x)).const_mul 2)
    have hrd := (hderiv.congr_of_eventuallyEq hev (hd_tau x hx.le))
    rw [tauRightSecondDeriv_def]
    exact (hasRightDerivAt_iff.2 hrd).rightDeriv_eq
  obtain ⟨m₀, hm₀⟩ := nonempty_transformedFrechetMeans hY hτ hint_τ
  have hm₀' : m₀ ∈ frechetMeans P Y o :=
    mem_frechetMeans_iff.2 (mem_transformedFrechetMeans_iff.1 hm₀)
  have hsub : (frechetMeans P Y o).Subsingleton := by
    intro m₁ hm₁ m₂ hm₂
    by_contra hne
    have hm₁' := mem_frechetMeans_iff.1 hm₁
    have hm₂' := isTransformedFrechetMean_iff.1 (mem_frechetMeans_iff.1 hm₂)
    have hineq := varFunctional_ge_half_dist_sq_integral_tauRightSecondDeriv hY hτ hint_τ hm₁' m₂
    have hpos_m : ∀ ω, 0 < max (dist (Y ω) m₁) (dist (Y ω) m₂) := fun ω ↦ by
      have ht := dist_triangle m₁ (Y ω) m₂
      rw [dist_comm m₁ (Y ω)] at ht
      have hd : 0 < dist m₁ m₂ := dist_pos.2 hne
      linarith [le_max_left (dist (Y ω) m₁) (dist (Y ω) m₂),
        le_max_right (dist (Y ω) m₁) (dist (Y ω) m₂)]
    have hcon : (fun ω ↦ tauRightSecondDeriv τ (max (dist (Y ω) m₁) (dist (Y ω) m₂))) =
        fun _ ↦ 2 := funext fun ω ↦ h2d _ (hpos_m ω)
    rw [hcon, integral_const, probReal_univ, smul_eq_mul, one_mul] at hineq
    have hint_z (z : Q) : Integrable (fun ω ↦ τ (dist (Y ω) z) - τ (dist (Y ω) o)) P :=
      integrable_tau_dist_sub hY hτ.toIsClassS hint_τ z o
    have hzero : varFunctional τ P Y m₁ m₂ ≤ 0 := by
      have h12 : varFunctional τ P Y o m₂ ≤ varFunctional τ P Y o m₁ := hm₂'.2 m₁
      have hsub_eq := varFunctional_sub_eq (hint_z m₂) (hint_z m₁)
      linarith
    have hdist_pos : 0 < dist m₂ m₁ ^ 2 := sq_pos_of_pos (dist_pos.2 (Ne.symm hne))
    linarith
  refine ⟨⟨m₀, hm₀', fun m hm ↦ hsub hm hm₀'⟩, fun m hm q ↦ ?_⟩
  by_cases hqm : q = m
  · subst hqm; simp [varFunctional_def]
  have hineq := varFunctional_ge_half_dist_sq_integral_tauRightSecondDeriv hY hτ hint_τ
    (mem_frechetMeans_iff.1 hm) q
  have hpos_m : ∀ ω, 0 < max (dist (Y ω) m) (dist (Y ω) q) := fun ω ↦ by
    have ht := dist_triangle m (Y ω) q
    rw [dist_comm m (Y ω)] at ht
    have hd : 0 < dist m q := dist_pos.2 (Ne.symm hqm)
    linarith [le_max_left (dist (Y ω) m) (dist (Y ω) q),
      le_max_right (dist (Y ω) m) (dist (Y ω) q)]
  have hcon : (fun ω ↦ tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) q))) =
      fun _ ↦ 2 := funext fun ω ↦ h2d _ (hpos_m ω)
  rw [hcon, integral_const, probReal_univ, smul_eq_mul, one_mul] at hineq
  linarith

/-- Proposition `prp:vi:hadamard` (Sturm 2003, Proposition 4.4): a complete metric space
$(\mathcal{Q}, d)$ is Hadamard if and only if every $\mathcal{Q}$-valued probability law with
finite first moment has a Fréchet mean satisfying $\mathbb{E}[d(Y, q)^2 - d(Y, m)^2] \ge d(q, m)^2$
for all $q \in \mathcal{Q}$. -/
theorem isHadamardCN_iff_forall_varFunctional_sq_ge {Q : Type*} [MetricSpace Q] [CompleteSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] :
    IsHadamardCN Q ↔
      ∀ (P : Measure Q) [IsProbabilityMeasure P] (o : Q),
        Integrable (fun y ↦ dist y o) P →
        (∃! m : Q, m ∈ frechetMeans P id o) ∧
          ∀ m ∈ frechetMeans P id o, ∀ q : Q,
            dist q m ^ 2 ≤ varFunctional (fun x ↦ x ^ 2) P id m q := by
  constructor
  · intro hQ P hP o hint
    exact variance_inequality_sq_of_isHadamardCN hQ measurable_id hint
  · intro hall
    refine (isHadamardCN_iff).2 ⟨‹CompleteSpace Q›, fun y₀ y₁ ↦ ?_⟩
    let P : Measure Q := (1 / 2 : ℝ≥0∞) • Measure.dirac y₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac y₁
    have hP : IsProbabilityMeasure P := by
      refine ⟨?_⟩
      simp [P, add_apply, smul_apply, smul_eq_mul, ENNReal.inv_two_add_inv_two]
    have hint : Integrable (fun y ↦ dist y y₀) P := by
      have h1 : Integrable (fun y ↦ dist y y₀) ((1 / 2 : ℝ≥0∞) • Measure.dirac y₀) :=
        (integrable_dirac (f := fun y ↦ dist y y₀) (by simp)).smul_measure (by norm_num)
      have h2 : Integrable (fun y ↦ dist y y₀) ((1 / 2 : ℝ≥0∞) • Measure.dirac y₁) :=
        (integrable_dirac (f := fun y ↦ dist y y₀) (by simp)).smul_measure (by norm_num)
      exact h1.add_measure h2
    obtain ⟨⟨m, hm, -⟩, hvi⟩ := hall P y₀ hint
    refine ⟨m, fun q ↦ ?_⟩
    have hq := hvi m hm q
    have hint_diff : Integrable (fun y ↦ dist y q ^ 2 - dist y m ^ 2) P :=
      (((isTransformedFrechetMean_iff.1 (mem_frechetMeans_iff.1 hm)).1 q).sub
        ((isTransformedFrechetMean_iff.1 (mem_frechetMeans_iff.1 hm)).1 m)).congr
        (ae_of_all P fun y ↦ by dsimp; ring)
    have hmeas : StronglyMeasurable (fun y : Q ↦ dist y q ^ 2 - dist y m ^ 2) :=
      (((continuous_id.dist continuous_const).pow 2).sub
        ((continuous_id.dist continuous_const).pow 2)).stronglyMeasurable
    have hint0 : Integrable (fun y ↦ dist y q ^ 2 - dist y m ^ 2)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac y₀) :=
      (integrable_dirac (f := fun y ↦ dist y q ^ 2 - dist y m ^ 2) (by simp)).smul_measure
        (by norm_num)
    have hint1 : Integrable (fun y ↦ dist y q ^ 2 - dist y m ^ 2)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac y₁) :=
      (integrable_dirac (f := fun y ↦ dist y q ^ 2 - dist y m ^ 2) (by simp)).smul_measure
        (by norm_num)
    have hval : varFunctional (fun x ↦ x ^ 2) P id m q =
        (1 / 2 : ℝ) * (dist y₀ q ^ 2 - dist y₀ m ^ 2) +
          (1 / 2 : ℝ) * (dist y₁ q ^ 2 - dist y₁ m ^ 2) := by
      rw [varFunctional_def]
      dsimp only [P, id_eq]
      rw [integral_add_measure hint0 hint1,
        integral_smul_measure, integral_smul_measure,
        integral_dirac' _ y₀ hmeas, integral_dirac' _ y₁ hmeas]
      simp [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have htri : dist y₀ y₁ ≤ dist y₀ m + dist y₁ m := by
      simpa only [dist_comm y₁ m] using dist_triangle y₀ m y₁
    have hamgm : dist y₀ y₁ ^ 2 / 4 ≤ (dist y₀ m ^ 2 + dist y₁ m ^ 2) / 2 := by
      nlinarith [sq_nonneg (dist y₀ m - dist y₁ m), sq_nonneg (dist y₀ m + dist y₁ m - dist y₀ y₁),
        dist_nonneg (x := y₀) (y := y₁)]
    rw [hval] at hq
    linarith

end SturmCharacterization

/-! ### Convex affine extension and universal existence (`thm:varinequ` Remarks (iii)–(iv)) -/

section RemarksThreeAndFour

/-- Remark (iii) after `thm:varinequ` (`sec_varineq_hadamard.tex:126-129`), ray form: by
geodesic convexity of the variance functional (`lmm:closedBoundedConvex`), any lower bound on
the variance functional at radius `r > 0` along the geodesic ray `m → q` extends affinely to
all `q` with `r ≤ dist q m`. -/
theorem varFunctional_ge_affine_of_ge_dist {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} (hY : Measurable Y)
    {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ) {o m q : Q}
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P)
    {r : ℝ} (hr : 0 < r) (hrq : r ≤ dist q m) :
    let p := catZeroUnitGeodesic m q r
    varFunctional τ P Y m p + (varFunctional τ P Y m p / r) * (dist q m - r) ≤
        varFunctional τ P Y m q ∧
      varFunctional τ P Y m p + (varFunctional τ P Y m p / r) * (dist q m - r) =
        (varFunctional τ P Y m p / r) * dist q m := by
  intro p
  have hqm_pos : 0 < dist q m := hr.trans_le hrq
  have hqm_ne : q ≠ m := dist_pos.1 hqm_pos
  have hv_conv := (isGeodesicallyConvexFun_iff.1
    (varFunctional_isGeodesicallyConvexFun hY hτ hint)) m q hqm_ne.symm
  set θ : ℝ := r / dist q m
  have hθ_pos : 0 < θ := div_pos hr hqm_pos
  have hθ_le : θ ≤ 1 := (div_le_one hqm_pos).2 hrq
  have hconv := hv_conv.2 (left_mem_Icc.2 dist_nonneg) (right_mem_Icc.2 dist_nonneg)
    (sub_nonneg.2 hθ_le) hθ_pos.le (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at hconv
  have hθ_mul : θ * dist m q = r := by dsimp [θ]; rw [dist_comm m q, div_mul_cancel₀ _ hqm_pos.ne']
  rw [hθ_mul, catZeroUnitGeodesic_zero, catZeroUnitGeodesic_dist] at hconv
  change varFunctional τ P Y o p ≤
    (1 - θ) * varFunctional τ P Y o m + θ * varFunctional τ P Y o q at hconv
  have hint_all (z : Q) : Integrable (fun ω ↦ τ (dist (Y ω) z) - τ (dist (Y ω) o)) P :=
    integrable_tau_dist_sub hY hτ.toIsClassS hint z o
  have hp_eq := varFunctional_sub_eq (hint_all p) (hint_all m)
  have hq_eq := varFunctional_sub_eq (hint_all q) (hint_all m)
  have hconv' : varFunctional τ P Y m p ≤ θ * varFunctional τ P Y m q := by
    have halg : (1 - θ) * varFunctional τ P Y o m + θ * varFunctional τ P Y o q =
        varFunctional τ P Y o m + θ * (varFunctional τ P Y o q - varFunctional τ P Y o m) := by
      ring
    rw [halg, ← hq_eq] at hconv
    linarith
  have hdiv := (div_le_iff₀' hθ_pos).2 hconv'
  have heq_rhs : varFunctional τ P Y m p / θ = (varFunctional τ P Y m p / r) * dist q m := by
    dsimp [θ]; field_simp [hr.ne', hqm_pos.ne']
  have heq_aff : varFunctional τ P Y m p + (varFunctional τ P Y m p / r) * (dist q m - r) =
      (varFunctional τ P Y m p / r) * dist q m := by
    field_simp [hr.ne']; ring
  exact ⟨by linarith, heq_aff⟩

/-- Remark (iii) after `thm:varinequ` (`sec_varineq_hadamard.tex:126-129`), `thm:varinequ`
extension form: if the lower bound from `thm:varinequ` at radius `r > 0` around a $\tau$-Fréchet
mean `m` is uniformly at least `c > 0`, then `varFunctional τ P Y m q` satisfies the affine lower
bound `c + (c / r) * (dist q m - r) = (c / r) * dist q m` for all `q` with `r ≤ dist q m`. -/
theorem varFunctional_ge_affine_of_varinequ_sphere {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} (hY : Measurable Y)
    {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ) {o m : Q}
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P)
    (hm : IsTransformedFrechetMean τ P Y o m) {r c : ℝ} (hr : 0 < r)
    (hc_sphere : ∀ p : Q, dist p m = r →
      c ≤ (1 / 2 : ℝ) * r ^ 2 *
        (∫ ω, tauRightSecondDeriv τ (max (dist (Y ω) m) (dist (Y ω) p)) ∂P))
    {q : Q} (hrq : r ≤ dist q m) :
    c + (c / r) * (dist q m - r) ≤ varFunctional τ P Y m q ∧
      c + (c / r) * (dist q m - r) = (c / r) * dist q m := by
  set p := catZeroUnitGeodesic m q r
  have hp_dist : dist p m = r := by
    have hd := (isUnitSpeedGeodesicOn_iff.1
      (isUnitSpeedGeodesicOn_catZeroUnitGeodesic m q)).2 r ⟨hr.le, by rw [dist_comm]; exact hrq⟩
      0 (left_mem_Icc.2 dist_nonneg)
    simpa [p, catZeroUnitGeodesic_zero, sub_zero, abs_of_pos hr] using hd
  have hp_vi : c ≤ varFunctional τ P Y m p := by
    have h1 := hc_sphere p hp_dist
    have h2 := varFunctional_ge_half_dist_sq_integral_tauRightSecondDeriv hY hτ hint hm p
    rw [hp_dist] at h2
    exact h1.trans h2
  obtain ⟨hray, _⟩ := varFunctional_ge_affine_of_ge_dist hY hτ hint hr hrq
  have heq_aff : c + (c / r) * (dist q m - r) = (c / r) * dist q m := by
    field_simp [hr.ne']; ring
  have hcmp : (c / r) * dist q m ≤ (varFunctional τ P Y m p / r) * dist q m :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp_vi hr.le) dist_nonneg
  exact ⟨by linarith, heq_aff⟩

/-- Remark (iv) after `thm:varinequ` (`sec_varineq_hadamard.tex:130`, citing Schötz 2022,
Lemma C.3): for every measurable random variable `Y` taking values in a pseudometric space `Q`
with probability measure `P` (with no moment assumptions), there exists `τ ∈ S₀⁺` (`logCosh`)
such that `tauRightSecondDeriv τ x > 0` for all `x > 0` and `tauDeriv τ (dist (Y ω) o)` is
`P`-integrable for every `o : Q`. -/
theorem exists_isClassS0Plus_tauRightSecondDeriv_pos_integrable {Ω Q : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Q] [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → Q} (hY : Measurable Y) :
    ∃ τ : ℝ → ℝ, IsClassS0Plus τ ∧ (∀ x ∈ Ioi (0 : ℝ), 0 < tauRightSecondDeriv τ x) ∧
      ∀ o : Q, Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P := by
  refine ⟨logCosh, logCosh_mem_isClassS0Plus, ?_, ?_⟩
  · have hderiv_eq : ∀ y : ℝ, deriv logCosh y = Real.sinh y / Real.cosh y := fun y ↦ by
      have heq : (fun z : ℝ ↦ Real.log (Real.cosh z)) = logCosh :=
        funext fun z ↦ (logCosh_def z).symm
      have hd := (Real.hasDerivAt_cosh y).log (Real.cosh_pos y).ne'
      rw [heq] at hd
      exact hd.deriv
    intro x hx
    have hev : tauDeriv logCosh =ᶠ[𝓝[>] x] fun y ↦ Real.sinh y / Real.cosh y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [tauDeriv_of_pos (hx.trans hy), hderiv_eq y]
    have hx_val : tauDeriv logCosh x = Real.sinh x / Real.cosh x := by
      rw [tauDeriv_of_pos hx, hderiv_eq x]
    have hds : HasDerivAt (fun y : ℝ ↦ Real.sinh y / Real.cosh y) (1 / Real.cosh x ^ 2) x := by
      have hc := (Real.cosh_pos x).ne'
      convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc using 1
      have hsq := Real.cosh_sq_sub_sinh_sq x
      field_simp [hc]; linarith [hsq]
    rw [tauRightSecondDeriv_def,
      (hasRightDerivAt_iff.2
        (hds.hasDerivWithinAt.congr_of_eventuallyEq hev hx_val)).rightDeriv_eq]
    exact one_div_pos.2 (pow_pos (Real.cosh_pos x) 2)
  · intro o
    have hcont : ContinuousOn (tauDeriv logCosh) (Ici 0) :=
      continuousOn_tauDeriv_of_isClassS logCosh_mem_isClassS0Plus.toIsClassS
    have hcont_max : Continuous (fun x : ℝ ↦ tauDeriv logCosh (max x 0)) :=
      hcont.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
    have hmeas : Measurable (fun ω ↦ tauDeriv logCosh (dist (Y ω) o)) := by
      have heq : (fun ω ↦ tauDeriv logCosh (dist (Y ω) o)) =
          fun ω ↦ tauDeriv logCosh (max (dist (Y ω) o) 0) := by
        ext ω; rw [max_eq_left dist_nonneg]
      rw [heq]
      exact hcont_max.measurable.comp ((continuous_id.dist continuous_const).measurable.comp hY)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
    have hnonneg : 0 ≤ tauDeriv logCosh (dist (Y ω) o) :=
      tauDeriv_nonneg logCosh_mem_isClassS0Plus.toIsClassS _ (mem_Ici.2 dist_nonneg)
    have hle1 : tauDeriv logCosh (dist (Y ω) o) ≤ 1 := by
      rcases (dist_nonneg (x := Y ω) (y := o)).eq_or_lt with h0 | hp
      · rw [← h0, tauDeriv_zero]
        have htr : Tendsto (tauDeriv logCosh) (𝓝[>] 0) (𝓝 (tauDeriv logCosh 0)) :=
          ((continuousOn_tauDeriv_of_isClassS logCosh_mem_isClassS0Plus.toIsClassS) 0
            (mem_Ici.2 le_rfl)).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
        have hlim : Tendsto (fun y : ℝ ↦ Real.sinh y / Real.cosh y) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun y : ℝ ↦ Real.sinh y / Real.cosh y) :=
            Real.continuous_sinh.div Real.continuous_cosh fun y ↦ (Real.cosh_pos y).ne'
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        have htr' : Tendsto (fun y : ℝ ↦ Real.sinh y / Real.cosh y) (𝓝[>] 0)
            (𝓝 (tauDeriv logCosh 0)) :=
          htr.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ by
            have heq : (fun z : ℝ ↦ Real.log (Real.cosh z)) = logCosh :=
              funext fun z ↦ (logCosh_def z).symm
            have hd := (Real.hasDerivAt_cosh y).log (Real.cosh_pos y).ne'
            rw [heq] at hd
            rw [tauDeriv_of_pos (mem_Ioi.1 hy), hd.deriv])
        rw [← tauDeriv_zero, tendsto_nhds_unique htr' hlim]
        exact zero_le_one
      · have heq : (fun z : ℝ ↦ Real.log (Real.cosh z)) = logCosh :=
          funext fun z ↦ (logCosh_def z).symm
        have hd := (Real.hasDerivAt_cosh (dist (Y ω) o)).log (Real.cosh_pos _).ne'
        rw [heq] at hd
        rw [tauDeriv_of_pos hp, hd.deriv, div_le_one (Real.cosh_pos _)]
        have hsq := Real.cosh_sq_sub_sinh_sq (dist (Y ω) o)
        nlinarith [Real.cosh_pos (dist (Y ω) o)]
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hle1

end RemarksThreeAndFour

end

end Papers.arxiv_2310_13668
