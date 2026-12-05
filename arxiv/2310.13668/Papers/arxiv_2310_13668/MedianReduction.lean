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
public import Papers.arxiv_2310_13668.GeneralMetric
import Papers.arxiv_2310_13668.HadamardMeans
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Affine-Tail Transformation Reduction to the Fréchet Median (General Metric Spaces)

Formalization of the affine-tail characterization for finite flat threshold $x_0 < \infty$ and
the metric-space half of Theorem `thm:affinereduction` (Section 6.1,
`sec_varineq_hadamard_median.tex`) of Christof Schötz, *Variance Inequalities for Transformed
Fréchet Means in Hadamard Spaces*, `arXiv:2310.13668v1`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### Affine-tail structure when `tauFlatThreshold τ < ⊤` -/

section AffineTail

private lemma intervalIntegrable_tauDeriv_local {τ : ℝ → ℝ} (hτ : IsClassS τ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (tauDeriv τ) volume a b :=
  ((continuousOn_tauDeriv_of_isClassS hτ).mono (by
    rw [uIcc_of_le hab]; exact fun _ hx ↦ mem_Ici.2 (ha.trans hx.1))).intervalIntegrable

/-- When `τ ∈ S₀⁺` and `tauFlatThreshold τ < ⊤`, let `x₀ = (tauFlatThreshold τ).toReal`,
`b = tauDeriv τ x₀`, and `a = τ x₀ - b * x₀`. Then `0 < b`, `tauDeriv τ ≤ b` on `[0, ∞)`,
`tauDeriv τ = b` on `[x₀, ∞)`, `a + b * x < τ x` on `[0, x₀)`, and `τ x = a + b * x` on
`[x₀, ∞)`. -/
theorem tauFlatThreshold_lt_top_affine {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ)
    (hx₀_fin : tauFlatThreshold τ < ⊤) :
    let x₀ := (tauFlatThreshold τ).toReal
    let b := tauDeriv τ x₀
    let a := τ x₀ - b * x₀
    0 < b ∧
      (∀ x ≥ 0, tauDeriv τ x ≤ b) ∧
      (∀ x ≥ x₀, tauDeriv τ x = b) ∧
      (∀ x ∈ Ico (0 : ℝ) x₀, a + b * x < τ x) ∧
      (∀ x ≥ x₀, τ x = a + b * x) := by
  intro x₀ b a
  have hx₀_ofReal : ENNReal.ofReal x₀ = tauFlatThreshold τ :=
    ENNReal.ofReal_toReal hx₀_fin.ne
  have h2d_zero_gt : ∀ x : ℝ, x₀ < x → tauRightSecondDeriv τ x = 0 := by
    intro x hx
    have hx_pos : 0 < x := lt_of_le_of_lt ENNReal.toReal_nonneg hx
    have hlt : tauFlatThreshold τ < ENNReal.ofReal x := by
      rw [← hx₀_ofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff hx_pos).2 hx
    rw [tauFlatThreshold_def] at hlt
    have hne : {r : ℝ≥0∞ | ∃ y : ℝ, 0 < y ∧ ENNReal.ofReal y = r ∧
        tauRightSecondDeriv τ y = 0}.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hlt
    obtain ⟨r, ⟨y, hy_pos, rfl, hy0⟩, hy_lt⟩ := exists_lt_of_csInf_lt hne hlt
    have hyx : y < x := (ENNReal.ofReal_lt_ofReal_iff hx_pos).1 hy_lt
    have hanti := tauRightSecondDeriv_antitoneOn hτ.toIsClassS hy_pos hx_pos hyx.le
    have hnn := tauRightSecondDeriv_nonneg hτ.toIsClassS hx_pos
    linarith
  have hderiv_gt_eq : ∀ u v : ℝ, x₀ < u → u ≤ v → tauDeriv τ u = tauDeriv τ v := by
    intro u v hu huv
    have hu_pos : 0 < u := lt_of_le_of_lt ENNReal.toReal_nonneg hu
    have hv_pos : 0 < v := hu_pos.trans_le huv
    have hle : tauDeriv τ u ≤ tauDeriv τ v :=
      tauDeriv_monotoneOn hτ.toIsClassS (mem_Ici.2 hu_pos.le) (mem_Ici.2 hv_pos.le) huv
    have hlin := tauDeriv_le_linear_tauRightSecondDeriv hτ.toIsClassS hu_pos hv_pos.le
    rw [h2d_zero_gt u hu, zero_mul, add_zero] at hlin
    exact le_antisymm hle hlin
  have hderiv_ge_eq : ∀ x : ℝ, x₀ ≤ x → tauDeriv τ x = b := by
    intro x hx
    have hcont : ContinuousOn (tauDeriv τ) (Ici 0) :=
      continuousOn_tauDeriv_of_isClassS hτ.toIsClassS
    let s : ℕ → ℝ := fun n ↦ x + 1 / (n + 1 : ℝ)
    have hs_gt (n : ℕ) : x₀ < s n := by
      have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    have hs_lim : Tendsto s atTop (𝓝 x) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat
    let hs0 : ℕ → ℝ := fun n ↦ x₀ + 1 / (n + 1 : ℝ)
    have hs0_gt (n : ℕ) : x₀ < hs0 n := by
      have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    have hs0_lim : Tendsto hs0 atTop (𝓝 x₀) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := x₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hconst : ∀ n : ℕ, tauDeriv τ (s n) = tauDeriv τ (hs0 0) := fun n ↦ by
      rcases le_total (s n) (hs0 0) with hle | hle
      · exact hderiv_gt_eq (s n) (hs0 0) (hs_gt n) hle
      · exact (hderiv_gt_eq (hs0 0) (s n) (hs0_gt 0) hle).symm
    have hconst0 : ∀ n : ℕ, tauDeriv τ (hs0 n) = tauDeriv τ (hs0 0) := fun n ↦ by
      rcases le_total (hs0 n) (hs0 0) with hle | hle
      · exact hderiv_gt_eq (hs0 n) (hs0 0) (hs0_gt n) hle
      · exact (hderiv_gt_eq (hs0 0) (hs0 n) (hs0_gt 0) hle).symm
    have hlim1 : Tendsto (fun n ↦ tauDeriv τ (s n)) atTop (𝓝 (tauDeriv τ x)) :=
      (hcont x (mem_Ici.2 (ENNReal.toReal_nonneg.trans hx))).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hs_lim, Eventually.of_forall fun n ↦
          mem_Ici.2 (by linarith [ENNReal.toReal_nonneg (a := tauFlatThreshold τ),
            (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))])⟩)
    have hlim2 : Tendsto (fun n ↦ tauDeriv τ (hs0 n)) atTop (𝓝 b) :=
      (hcont x₀ (mem_Ici.2 ENNReal.toReal_nonneg)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hs0_lim, Eventually.of_forall fun n ↦
          mem_Ici.2 (by linarith [ENNReal.toReal_nonneg (a := tauFlatThreshold τ),
            (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))])⟩)
    have h1 := tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr fun n ↦ (hconst n).symm)
    have h2 := tendsto_nhds_unique hlim2 (tendsto_const_nhds.congr fun n ↦ (hconst0 n).symm)
    exact h1.trans h2.symm
  have hb_pos : 0 < b := by
    have h1 := hderiv_ge_eq (max x₀ 1) (le_max_left _ _)
    rw [← h1]
    exact hτ.deriv_pos _ (mem_Ioi.2 (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
  have hd_le_b : ∀ x ≥ 0, tauDeriv τ x ≤ b := fun x hx ↦ by
    rcases le_or_gt x₀ x with hge | hlt
    · exact (hderiv_ge_eq x hge).le
    · exact tauDeriv_monotoneOn hτ.toIsClassS (mem_Ici.2 hx)
        (mem_Ici.2 ENNReal.toReal_nonneg) hlt.le
  have htau_ge : ∀ x ≥ x₀, τ x = a + b * x := fun x hx ↦ by
    have hint := integral_tauDeriv_eq_sub hτ.toIsClassS ENNReal.toReal_nonneg hx
    have hcon : EqOn (tauDeriv τ) (fun _ ↦ b) (uIcc x₀ x) := by
      intro u hu
      rw [uIcc_of_le hx] at hu
      exact hderiv_ge_eq u hu.1
    rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const,
      smul_eq_mul] at hint
    dsimp [a]
    linarith
  have htau_lt : ∀ x ∈ Ico (0 : ℝ) x₀, a + b * x < τ x := by
    intro x ⟨hx1, hx2⟩
    set y := (x + x₀) / 2
    have hxy : x < y := by dsimp [y]; linarith
    have hyx₀ : y < x₀ := by dsimp [y]; linarith
    have hy_pos : 0 < y := lt_of_le_of_lt hx1 hxy
    have hy_lt_thr : ENNReal.ofReal y < tauFlatThreshold τ := by
      rw [← hx₀_ofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hy_pos hyx₀)).2 hyx₀
    have h2d_pos : 0 < tauRightSecondDeriv τ y := by
      refine lt_of_le_of_ne (tauRightSecondDeriv_nonneg hτ.toIsClassS hy_pos) ?_
      intro hz
      have hmem : ENNReal.ofReal y ∈
          {r : ℝ≥0∞ | ∃ z : ℝ, 0 < z ∧ ENNReal.ofReal z = r ∧
            tauRightSecondDeriv τ z = 0} := ⟨y, hy_pos, rfl, hz.symm⟩
      rw [tauFlatThreshold_def] at hy_lt_thr
      exact not_le_of_gt hy_lt_thr (sInf_le hmem)
    have hdy_lt : tauDeriv τ y < b := by
      have hle := hd_le_b y hy_pos.le
      refine lt_of_le_of_ne hle ?_
      intro hyeq
      have hconst : EqOn (tauDeriv τ) (fun _ ↦ b) (Ici y) := fun u hu ↦ by
        rcases le_or_gt x₀ u with hge | hlt
        · exact hderiv_ge_eq u hge
        · have h1 := tauDeriv_monotoneOn hτ.toIsClassS (mem_Ici.2 hy_pos.le)
            (mem_Ici.2 (hy_pos.le.trans hu)) hu
          have h2 := hd_le_b u (hy_pos.le.trans hu)
          linarith
      have hrd : HasRightDerivAt (tauDeriv τ) 0 y := by
        rw [hasRightDerivAt_iff]
        have hconst_d : HasDerivWithinAt (fun _ : ℝ ↦ b) 0 (Ioi y) y :=
          hasDerivWithinAt_const y (Ioi y) b
        exact hconst_d.congr (fun u hu ↦ hconst (le_of_lt hu)) (hconst le_rfl)
      have hz := hrd.rightDeriv_eq
      rw [← tauRightSecondDeriv_def] at hz
      linarith
    have hint1 := integral_tauDeriv_eq_sub hτ.toIsClassS hx1 hxy.le
    have hint2 := integral_tauDeriv_eq_sub hτ.toIsClassS hy_pos.le hyx₀.le
    have hle1 : ∫ u in x..y, tauDeriv τ u ≤ tauDeriv τ y * (y - x) := by
      have hmono : ∫ u in x..y, tauDeriv τ u ≤ ∫ _ in x..y, tauDeriv τ y := by
        refine intervalIntegral.integral_mono_on hxy.le
          (intervalIntegrable_tauDeriv_local hτ.toIsClassS hx1 hxy.le)
          intervalIntegrable_const fun u hu ↦ ?_
        exact tauDeriv_monotoneOn hτ.toIsClassS (mem_Ici.2 (hx1.trans hu.1))
          (mem_Ici.2 hy_pos.le) hu.2
      simpa [smul_eq_mul, mul_comm] using hmono
    have hle2 : ∫ u in y..x₀, tauDeriv τ u ≤ b * (x₀ - y) := by
      have hmono : ∫ u in y..x₀, tauDeriv τ u ≤ ∫ _ in y..x₀, b := by
        refine intervalIntegral.integral_mono_on hyx₀.le
          (intervalIntegrable_tauDeriv_local hτ.toIsClassS hy_pos.le hyx₀.le)
          intervalIntegrable_const fun u hu ↦ hd_le_b u (hy_pos.le.trans hu.1)
      simpa [smul_eq_mul, mul_comm] using hmono
    have hstrict : tauDeriv τ y * (y - x) < b * (y - x) :=
      mul_lt_mul_of_pos_right hdy_lt (sub_pos.2 hxy)
    dsimp [a]
    linarith
  exact ⟨hb_pos, hd_le_b, hderiv_ge_eq, htau_lt, htau_ge⟩

end AffineTail

/-! ### Reduction to the Fréchet median (`thm:affinereduction`) -/

section AffineReduction

/-- Helper: when `τ ∈ S₀⁺` and `tauFlatThreshold τ < ⊤`, `tauDeriv τ (dist (Y ω) q)` is
bounded and integrable for every `q : Q`. -/
private lemma integrable_tauDeriv_of_tauFlatThreshold_lt_top {Ω Q : Type*} [MeasurableSpace Ω]
    [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Q} (hY : Measurable Y) {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ)
    (hx₀_fin : tauFlatThreshold τ < ⊤) (q : Q) :
    Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) q)) P := by
  obtain ⟨-, hd_le, -, -, -⟩ := tauFlatThreshold_lt_top_affine hτ hx₀_fin
  have hcont : Continuous (fun x : ℝ ↦ tauDeriv τ (max x 0)) :=
    (continuousOn_tauDeriv_of_isClassS hτ.toIsClassS).comp_continuous
      (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hmeas : Measurable (fun ω ↦ tauDeriv τ (dist (Y ω) q)) := by
    have heq : (fun ω ↦ tauDeriv τ (dist (Y ω) q)) =
        fun ω ↦ tauDeriv τ (max (dist (Y ω) q) 0) := by
      ext ω; rw [max_eq_left dist_nonneg]
    rw [heq]
    exact hcont.measurable.comp ((continuous_id.dist continuous_const).measurable.comp hY)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (tauDeriv τ (tauFlatThreshold τ).toReal) (ae_of_all P fun ω ↦ ?_)
  have hnn := tauDeriv_nonneg hτ.toIsClassS (dist (Y ω) q) (mem_Ici.2 dist_nonneg)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hd_le (dist (Y ω) q) dist_nonneg

/-- Helper: `dist (Y ω) q - dist (Y ω) p` is bounded by `dist q p` and hence integrable on a
probability space. -/
lemma integrable_dist_sub {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Q} (hY : Measurable Y) (q p : Q) :
    Integrable (fun ω ↦ dist (Y ω) q - dist (Y ω) p) P := by
  have hmeas : Measurable (fun ω ↦ dist (Y ω) q - dist (Y ω) p) :=
    ((continuous_id.dist continuous_const).measurable.comp hY).sub
      ((continuous_id.dist continuous_const).measurable.comp hY)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (dist q p) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  simpa only [dist_comm] using abs_dist_sub_le q p (Y ω)

/-- The identity map `id : ℝ → ℝ` belongs to `S₀⁺`. -/
lemma isClassS0Plus_id : IsClassS0Plus id :=
  ⟨⟨monotoneOn_id, convexOn_id (convex_Ici 0), fun _ _ ↦ differentiableAt_id,
    (concaveOn_const (1 : ℝ) (convex_Ioi 0)).congr fun _ _ ↦ by simp⟩,
    rfl, fun _ hx ↦ by rw [tauDeriv_of_pos hx]; simp⟩

/-- Integrability of $\tau(d(Y, q)) - \tau(d(Y, o))$ when $\tau$ has finite flat
threshold $x_0$ and $Y$ has finite first moment. -/
lemma integrable_tau_dist_sub_of_flat {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Q} (hY : Measurable Y) {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ)
    (hx₀_fin : tauFlatThreshold τ < ⊤) (o q : Q) :
    Integrable (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) o)) P :=
  integrable_tau_dist_sub hY hτ.toIsClassS
    (integrable_tauDeriv_of_tauFlatThreshold_lt_top hY hτ hx₀_fin o) q o

/-- Equation (29) in `thm:affinereduction` holds in **every** metric space whenever `m ∈ B₀`:
`tauDeriv τ x₀ * varFunctional id P Y m q ≤ varFunctional τ P Y m q` for all `q : Q`, with
equality if and only if `q ∈ B₀`. -/
theorem varFunctional_ge_tauDeriv_mul_varFunctional_id_of_mem_b0 {Ω Q : Type*} [MeasurableSpace Ω]
    [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Q} (hY : Measurable Y) {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ)
    (hx₀_fin : tauFlatThreshold τ < ⊤) {m : Q}
    (hm_b0 : P.real {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} = 0) (q : Q) :
    let x₀ := (tauFlatThreshold τ).toReal
    tauDeriv τ x₀ * varFunctional id P Y m q ≤ varFunctional τ P Y m q ∧
      (tauDeriv τ x₀ * varFunctional id P Y m q = varFunctional τ P Y m q ↔
        P.real {ω | ENNReal.ofReal (dist (Y ω) q) < tauFlatThreshold τ} = 0) := by
  intro x₀
  set b := tauDeriv τ x₀
  set a := τ x₀ - b * x₀
  obtain ⟨-, -, -, htau_lt, htau_ge⟩ := tauFlatThreshold_lt_top_affine hτ hx₀_fin
  have hx₀_ofReal : ENNReal.ofReal x₀ = tauFlatThreshold τ :=
    ENNReal.ofReal_toReal hx₀_fin.ne
  have hm_null : P {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top P _)).1 hm_b0
  have hm_ae : ∀ᵐ ω ∂P, x₀ ≤ dist (Y ω) m := by
    filter_upwards [compl_mem_ae_iff.2 hm_null] with ω hω
    by_contra! hlt
    exact hω (by
      rw [mem_ofPred_eq, ← hx₀_ofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt dist_nonneg hlt)).2 hlt)
  have htau_m_ae : ∀ᵐ ω ∂P, τ (dist (Y ω) m) = a + b * dist (Y ω) m :=
    hm_ae.mono fun ω hω ↦ htau_ge _ hω
  have htau_ge_all (x : ℝ) (hx : 0 ≤ x) : a + b * x ≤ τ x := by
    rcases le_or_gt x₀ x with hge | hlt
    · dsimp [a, b]; rw [htau_ge x hge]
    · exact (htau_lt x ⟨hx, hlt⟩).le
  have hint_id : Integrable (fun ω ↦ dist (Y ω) q - dist (Y ω) m) P :=
    integrable_dist_sub hY q m
  have hint_τ : Integrable (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) m)) P :=
    integrable_tau_dist_sub_of_flat hY hτ hx₀_fin m q
  have hpt : ∀ᵐ ω ∂P, b * (dist (Y ω) q - dist (Y ω) m) ≤
      τ (dist (Y ω) q) - τ (dist (Y ω) m) := by
    filter_upwards [htau_m_ae] with ω hω
    have hq_ge := htau_ge_all (dist (Y ω) q) dist_nonneg
    linarith
  have hle : b * varFunctional id P Y m q ≤ varFunctional τ P Y m q := by
    rw [varFunctional_def, varFunctional_def, ← integral_const_mul]
    simp only [id_eq]
    exact integral_mono_ae (hint_id.const_mul b) hint_τ hpt
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hq_b0 ↦ ?_⟩⟩
  · set S : Set Ω := {ω | ENNReal.ofReal (dist (Y ω) q) < tauFlatThreshold τ}
    let D : Ω → ℝ := fun ω ↦
      (τ (dist (Y ω) q) - τ (dist (Y ω) m)) - b * (dist (Y ω) q - dist (Y ω) m)
    have hD_int : Integrable D P := hint_τ.sub (hint_id.const_mul b)
    have hD_nn : ∀ᵐ ω ∂P, 0 ≤ D ω := hpt.mono fun ω hω ↦ by dsimp [D]; linarith
    have hD_zero : ∫ ω, D ω ∂P = 0 := by
      rw [integral_sub hint_τ (hint_id.const_mul b), integral_const_mul]
      simp only [varFunctional_def, id_eq] at heq
      linarith
    have hD_ae_zero : ∀ᵐ ω ∂P, D ω = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hD_nn hD_int).1 hD_zero
    have hnull_S : P S = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 (hm_ae.and hD_ae_zero))
      intro ⟨h1, h2⟩
      have hlt : dist (Y ω) q < x₀ := by
        have hlt' : ENNReal.ofReal (dist (Y ω) q) < ENNReal.ofReal x₀ := by
          simpa [S, hx₀_ofReal] using hω
        by_cases hx₀_pos : 0 < x₀
        · exact (ENNReal.ofReal_lt_ofReal_iff hx₀_pos).1 hlt'
        · have hx₀0 : x₀ = 0 := le_antisymm (not_lt.1 hx₀_pos) ENNReal.toReal_nonneg
          rw [hx₀0, ENNReal.ofReal_zero] at hlt'
          exact absurd hlt' not_lt_zero
      have hs := htau_lt (dist (Y ω) q) ⟨dist_nonneg, hlt⟩
      have hm_eq := htau_ge _ h1
      dsimp [D] at h2
      linarith
    exact (measureReal_eq_zero_iff (measure_ne_top P _)).2 hnull_S
  · have hq_null : P {ω | ENNReal.ofReal (dist (Y ω) q) < tauFlatThreshold τ} = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P _)).1 hq_b0
    have hq_ae : ∀ᵐ ω ∂P, x₀ ≤ dist (Y ω) q := by
      filter_upwards [compl_mem_ae_iff.2 hq_null] with ω hω
      by_contra! hlt
      exact hω (by
        rw [mem_ofPred_eq, ← hx₀_ofReal]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt dist_nonneg hlt)).2 hlt)
    have hae_eq : ∀ᵐ ω ∂P,
        b * (dist (Y ω) q - dist (Y ω) m) = τ (dist (Y ω) q) - τ (dist (Y ω) m) := by
      filter_upwards [hm_ae, hq_ae] with ω h1 h2
      rw [htau_ge _ h1, htau_ge _ h2]
      ring
    rw [varFunctional_def, varFunctional_def, ← integral_const_mul]
    simp only [id_eq]
    exact integral_congr_ae hae_eq

/-- In **every** metric space, `B₀ ∩ frechetMedians P Y o ⊆ transformedFrechetMeans τ P Y o`. -/
theorem b0_inter_frechetMedians_subset_transformedFrechetMeans {Ω Q : Type*} [MeasurableSpace Ω]
    [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Q} (hY : Measurable Y) {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ)
    (hx₀_fin : tauFlatThreshold τ < ⊤) (o : Q) :
    {q : Q | P.real {ω | ENNReal.ofReal (dist (Y ω) q) < tauFlatThreshold τ} = 0} ∩
        frechetMedians P Y o ⊆
      transformedFrechetMeans τ P Y o := by
  intro m₀ ⟨hm₀_b0, hm₀_med⟩
  have hint_τ (q : Q) := integrable_tau_dist_sub_of_flat (P := P) hY hτ hx₀_fin o q
  have hint_id (q : Q) := integrable_dist_sub (P := P) hY q o
  rw [mem_transformedFrechetMeans_iff, isTransformedFrechetMean_iff_zero_le hint_τ]
  intro q
  have h1 := (varFunctional_ge_tauDeriv_mul_varFunctional_id_of_mem_b0 hY hτ hx₀_fin hm₀_b0 q).1
  have h2 := (isTransformedFrechetMean_iff_zero_le hint_id).1 (mem_frechetMedians_iff.1 hm₀_med) q
  have hb_nn : 0 ≤ tauDeriv τ (tauFlatThreshold τ).toReal :=
    (tauFlatThreshold_lt_top_affine hτ hx₀_fin).1.le
  exact (mul_nonneg hb_nn h2).trans h1

/-- Repaired general-metric form of `thm:affinereduction`: whenever `(B₀ ∩ frechetMedians P Y o)` is
nonempty, both `transformedFrechetMeans τ P Y o = B₀ ∩ frechetMedians P Y o` and eq. (29) hold
in arbitrary metric spaces. -/
theorem affineReduction_of_nonempty {Ω Q : Type*} [MeasurableSpace Ω]
    [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Q} (hY : Measurable Y) {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ)
    (hx₀_fin : tauFlatThreshold τ < ⊤) (o : Q)
    (hne : ({q : Q | P.real {ω | ENNReal.ofReal (dist (Y ω) q) < tauFlatThreshold τ} = 0} ∩
      frechetMedians P Y o).Nonempty) :
    transformedFrechetMeans τ P Y o =
      {q : Q | P.real {ω | ENNReal.ofReal (dist (Y ω) q) < tauFlatThreshold τ} = 0} ∩
        frechetMedians P Y o ∧
      ∀ m ∈ transformedFrechetMeans τ P Y o, ∀ q : Q,
        tauDeriv τ (tauFlatThreshold τ).toReal * varFunctional id P Y m q ≤
          varFunctional τ P Y m q := by
  let B₀ : Set Q := {q : Q | P.real {ω | ENNReal.ofReal (dist (Y ω) q) < tauFlatThreshold τ} = 0}
  have hsup : B₀ ∩ frechetMedians P Y o ⊆ transformedFrechetMeans τ P Y o :=
    b0_inter_frechetMedians_subset_transformedFrechetMeans hY hτ hx₀_fin o
  obtain ⟨m₀, hm₀_b0, hm₀_med⟩ := hne
  have hm₀_τ : m₀ ∈ transformedFrechetMeans τ P Y o := hsup ⟨hm₀_b0, hm₀_med⟩
  have hint_τ (q : Q) := integrable_tau_dist_sub_of_flat (P := P) hY hτ hx₀_fin o q
  have hint_id (q : Q) := integrable_dist_sub (P := P) hY q o
  have hsub : transformedFrechetMeans τ P Y o ⊆ B₀ ∩ frechetMedians P Y o := by
    intro m hm
    have h0_le_m : 0 ≤ varFunctional τ P Y m₀ m :=
      (isTransformedFrechetMean_iff_zero_le hint_τ).1 (mem_transformedFrechetMeans_iff.1 hm₀_τ) m
    have h0_le_m0 : 0 ≤ varFunctional τ P Y m m₀ :=
      (isTransformedFrechetMean_iff_zero_le hint_τ).1 (mem_transformedFrechetMeans_iff.1 hm) m₀
    have hneg : varFunctional τ P Y m₀ m = -varFunctional τ P Y m m₀ := by
      simp only [varFunctional_def, ← integral_neg]
      exact integral_congr_ae (ae_of_all P fun ω ↦ by ring)
    have hvm0 : varFunctional τ P Y m₀ m = 0 := by linarith
    have hge := varFunctional_ge_tauDeriv_mul_varFunctional_id_of_mem_b0 hY hτ hx₀_fin hm₀_b0 m
    have hb_pos : 0 < tauDeriv τ (tauFlatThreshold τ).toReal :=
      (tauFlatThreshold_lt_top_affine hτ hx₀_fin).1
    have h1_le : 0 ≤ varFunctional id P Y m₀ m :=
      (isTransformedFrechetMean_iff_zero_le hint_id).1 (mem_frechetMedians_iff.1 hm₀_med) m
    have hb1_nn : 0 ≤ tauDeriv τ (tauFlatThreshold τ).toReal * varFunctional id P Y m₀ m :=
      mul_nonneg hb_pos.le h1_le
    have hbm_eq : tauDeriv τ (tauFlatThreshold τ).toReal * varFunctional id P Y m₀ m =
        varFunctional τ P Y m₀ m := by linarith [hge.1]
    have hm_b0 : m ∈ B₀ := hge.2.1 hbm_eq
    have hmed_eq : varFunctional id P Y m₀ m = 0 := by
      have : tauDeriv τ (tauFlatThreshold τ).toReal * varFunctional id P Y m₀ m = 0 := by
        linarith
      exact (mul_eq_zero.1 this).resolve_left hb_pos.ne'
    have hm_med : m ∈ frechetMedians P Y o := by
      rw [mem_frechetMedians_iff, isTransformedFrechetMean_iff_zero_le hint_id]
      intro q
      have hq_ge := (isTransformedFrechetMean_iff_zero_le hint_id).1
        (mem_frechetMedians_iff.1 hm₀_med) q
      have hint_id' (z : Q) : Integrable (fun ω ↦ id (dist (Y ω) z) - id (dist (Y ω) o)) P :=
        hint_id z
      have hsub_id := varFunctional_sub_eq (hint_id' q) (hint_id' m)
      have hm₀_sub := varFunctional_sub_eq (hint_id' m) (hint_id' m₀)
      have hq₀_sub := varFunctional_sub_eq (hint_id' q) (hint_id' m₀)
      linarith
    exact ⟨hm_b0, hm_med⟩
  have heq : transformedFrechetMeans τ P Y o = B₀ ∩ frechetMedians P Y o :=
    Subset.antisymm hsub hsup
  refine ⟨heq, fun m hm q ↦ ?_⟩
  have hm_b0 : m ∈ B₀ := (heq ▸ hm).1
  exact (varFunctional_ge_tauDeriv_mul_varFunctional_id_of_mem_b0 hY hτ hx₀_fin hm_b0 q).1


end AffineReduction

end

end Papers.arxiv_2310_13668
