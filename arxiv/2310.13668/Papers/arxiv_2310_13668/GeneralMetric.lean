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
import Papers.arxiv_2310_13668.TransformationAsymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The Variance Functional, Moment Metric, and General Bounds

Formalization of the first half of Section 3 (`sec_varineq_general.tex`) of Christof Schötz,
*Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*, `arXiv:2310.13668v1`:

* Point-mass and identity-loss bounds (`prp:point:trivial`): `varFunctional_eq_of_ae_eq_const` and
  `varFunctional_id_ge_of_point`.
* Moment equivalence and the induced pseudometric `varAbsDist` (`prp:moment`):
  `integrable_tauDeriv_iff`, `varAbsDist`, `varAbsDist_le`, `varAbsDist_le_ball`, and
  `exists_pos_varAbsDist_le_ball`.
* General upper and lower variance bounds (`lmm:generalBound`): `varFunctional_le_upper`,
  `varFunctional_le_upper_near`, and `varFunctional_ge_lower`.
-/

public section

namespace Papers.arxiv_2310_13668

open Filter MeasureTheory Set
open scoped Topology ENNReal

noncomputable section

/-! ### Basic positivity and strict monotonicity helpers -/

/-- For $\tau \in \mathcal{S}_0^+$ and $x > 0$, $\tau(x) > 0$. -/
theorem pos_of_isClassS0Plus {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ) {x : ℝ} (hx : 0 < x) :
    0 < τ x := by
  have h1 := mul_pos hx (hτ.deriv_pos x hx)
  have h2 := mul_tauDeriv_le_two_mul_tau_sub_zero hτ.toIsClassS hx.le
  rw [hτ.map_zero, sub_zero] at h2
  linarith

/-- Every $\tau \in \mathcal{S}_0^+$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_of_isClassS0Plus {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ) :
    StrictMonoOn τ (Ici 0) := by
  intro x hx y hy hxy
  have hcc := mul_tauDeriv_add_le_abs_sub hτ.toIsClassS hx hy
  have hdx : 0 ≤ tauDeriv τ x := tauDeriv_nonneg hτ.toIsClassS x hx
  have hdy : 0 < tauDeriv τ y := hτ.deriv_pos y (lt_of_le_of_lt hx hxy)
  rw [abs_of_neg (sub_neg.2 hxy), neg_sub,
    abs_of_nonpos (sub_nonpos.2 (hτ.mono hx hy hxy.le)), neg_sub] at hcc
  nlinarith

private lemma measurable_dist_const {Q : Type*} [PseudoMetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] (q : Q) :
    Measurable (fun y : Q ↦ dist y q) :=
  (continuous_id.dist continuous_const).measurable

private lemma measurable_tau_dist {Ω Q : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {Y : Ω → Q} (hY : Measurable Y) {τ : ℝ → ℝ}
    (hτ : IsClassS τ) (q : Q) :
    Measurable (fun ω ↦ τ (dist (Y ω) q)) := by
  have hcont : Continuous (fun x : ℝ ↦ τ (max x 0)) :=
    (continuousOn_of_isClassS hτ).comp_continuous (continuous_id.max continuous_const)
      fun _ ↦ le_max_right _ _
  have heq : (fun ω ↦ τ (dist (Y ω) q)) = fun ω ↦ τ (max (dist (Y ω) q) 0) := by
    ext ω; rw [max_eq_left dist_nonneg]
  rw [heq]
  exact hcont.measurable.comp ((measurable_dist_const q).comp hY)

private lemma measurable_tauDeriv_add_dist {Ω Q : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Q] [MeasurableSpace Q] [BorelSpace Q] {Y : Ω → Q} (hY : Measurable Y)
    {τ : ℝ → ℝ} (hτ : IsClassS τ) {c : ℝ} (hc : 0 ≤ c) (q : Q) :
    Measurable (fun ω ↦ tauDeriv τ (c + dist (Y ω) q)) := by
  have hcont : Continuous (fun x : ℝ ↦ tauDeriv τ (max x 0)) :=
    (continuousOn_tauDeriv_of_isClassS hτ).comp_continuous (continuous_id.max continuous_const)
      fun _ ↦ le_max_right _ _
  have heq : (fun ω ↦ tauDeriv τ (c + dist (Y ω) q)) =
      fun ω ↦ tauDeriv τ (max (c + dist (Y ω) q) 0) := by
    ext ω; rw [max_eq_left (add_nonneg hc dist_nonneg)]
  rw [heq]
  exact hcont.measurable.comp ((measurable_const.add (measurable_dist_const q)).comp hY)

/-- Any transformation function in $\mathcal{S}_0^+$ is nonnegative on $[0, \infty)$. -/
lemma tau_nonneg {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ τ x :=
  hτ.map_zero ▸ hτ.mono (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx

private lemma tau_dist_sub_le_mul_tauDeriv_midpoint {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsClassS τ) (q p y : Q) :
    τ (dist y q) - τ (dist y p) ≤ dist q p * tauDeriv τ (dist q p / 2 + dist y p) := by
  have hcc := abs_sub_le_mul_tauDeriv_midpoint hτ (x := dist y q) (y := dist y p)
    dist_nonneg dist_nonneg
  have htri : |dist y q - dist y p| ≤ dist q p := by
    rw [dist_comm y q, dist_comm y p]
    exact abs_dist_sub_le q p y
  have hmid : (dist y q + dist y p) / 2 ≤ dist q p / 2 + dist y p := by
    linarith [dist_triangle y p q, dist_comm p q]
  have h0 : 0 ≤ (dist y q + dist y p) / 2 :=
    div_nonneg (add_nonneg dist_nonneg dist_nonneg) zero_le_two
  have hderiv := tauDeriv_monotoneOn hτ (mem_Ici.2 h0)
    (mem_Ici.2 (add_nonneg (div_nonneg dist_nonneg zero_le_two) dist_nonneg)) hmid
  have hnonneg := tauDeriv_nonneg hτ _ (mem_Ici.2 h0)
  exact (le_abs_self _).trans (hcc.trans (mul_le_mul htri hderiv hnonneg dist_nonneg))

/-! ### Trivial point-mass and identity-loss bounds (`prp:point:trivial`) -/

section PointTrivial

/-- Proposition `prp:point:trivial` (i): if $Y = p$ almost surely and $\tau \in \mathcal{S}_0^+$,
then the variance functional equals $\tau(d(q, p))$. -/
theorem varFunctional_eq_of_ae_eq_const {Ω Q : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ)
    {Y : Ω → Q} {p : Q} (hY : Y =ᵐ[P] fun _ ↦ p) (q : Q) :
    varFunctional τ P Y p q = τ (dist q p) := by
  rw [varFunctional_def]
  have hae : (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) p)) =ᵐ[P]
      fun _ ↦ τ (dist q p) := by
    filter_upwards [hY] with ω hω
    rw [hω, dist_self, hτ.map_zero, sub_zero, dist_comm]
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Proposition `prp:point:trivial` (ii): for the identity transformation $\tau = \mathrm{id}$,
$d(q, p) (\mathbb{P}(Y = p) - \mathbb{P}(Y \neq p)) \le \mathbb{E}[d(Y, q) - d(Y, p)]$. -/
theorem varFunctional_id_ge_of_point {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Q} (hY : Measurable Y) (p q : Q) :
    dist q p * (P.real {ω | Y ω = p} - P.real {ω | Y ω ≠ p}) ≤ varFunctional id P Y p q := by
  let A : Set Ω := {ω | Y ω = p}
  have hA : MeasurableSet A := hY (measurableSet_singleton p)
  have hmeas : Measurable (fun ω ↦ dist (Y ω) q - dist (Y ω) p) :=
    ((measurable_dist_const q).comp hY).sub ((measurable_dist_const p).comp hY)
  have hint_f : Integrable (fun ω ↦ dist (Y ω) q - dist (Y ω) p) P := by
    refine Integrable.mono' (integrable_const (dist q p)) hmeas.aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, dist_comm (Y ω) q, dist_comm (Y ω) p]
    exact abs_dist_sub_le q p (Y ω)
  have hint_ind₁ : Integrable (A.indicator fun _ ↦ dist q p) P :=
    (integrable_const (dist q p)).indicator hA
  have hint_ind₂ : Integrable (Aᶜ.indicator fun _ ↦ -dist q p) P :=
    (integrable_const (-dist q p)).indicator hA.compl
  have hle : ∀ ω, A.indicator (fun _ ↦ dist q p) ω + Aᶜ.indicator (fun _ ↦ -dist q p) ω ≤
      dist (Y ω) q - dist (Y ω) p := by
    intro ω
    by_cases hω : ω ∈ A
    · have hYp : Y ω = p := hω
      rw [indicator_of_mem hω, indicator_of_notMem (notMem_compl_iff.2 hω), add_zero, hYp,
        dist_self, sub_zero, dist_comm]
    · rw [indicator_of_notMem hω, indicator_of_mem hω, zero_add]
      linarith [dist_triangle (Y ω) q p, dist_comm q p]
  have him := integral_mono (hint_ind₁.add hint_ind₂) hint_f hle
  simp only [Pi.add_apply] at him
  rw [integral_add hint_ind₁ hint_ind₂, integral_indicator hA, integral_indicator hA.compl,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at him
  rw [varFunctional_def]
  simp only [id_eq]
  have hAc : Aᶜ = {ω | Y ω ≠ p} := rfl
  rw [hAc] at him
  linarith

end PointTrivial

/-! ### Moment equivalence and induced pseudometric (`prp:moment`) -/

section MomentAndAltMetric

/-- Proposition `prp:moment` (i): $\mathbb{E}[\tau'(d(Y, o))] < \infty$ if and only if
$\mathbb{E}[\tau'(d(Y, q))] < \infty$ for all $q \in \mathcal{Q}$. -/
theorem integrable_tauDeriv_iff {Ω Q : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Q} (hY : Measurable Y) {τ : ℝ → ℝ} (hτ : IsClassS τ) (o : Q) :
    Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P ↔
      ∀ q : Q, Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) q)) P := by
  refine ⟨fun ho q ↦ ?_, fun hq ↦ hq o⟩
  have hmeas : Measurable (fun ω ↦ tauDeriv τ (dist (Y ω) q)) := by
    simpa only [zero_add] using measurable_tauDeriv_add_dist hY hτ le_rfl q
  refine Integrable.mono' (ho.add (integrable_const (tauDeriv τ (dist o q))))
    hmeas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (tauDeriv_nonneg hτ _ (mem_Ici.2 dist_nonneg))]
  have hmono := tauDeriv_monotoneOn hτ (mem_Ici.2 dist_nonneg)
    (mem_Ici.2 (add_nonneg dist_nonneg dist_nonneg)) (dist_triangle (Y ω) o q)
  exact hmono.trans (tauDeriv_add_le hτ dist_nonneg dist_nonneg)

section VarAbsDistBasic

variable {Ω Q : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Q]

/-- Pseudometric $D(q, p) := \mathbb{E}[|\tau(d(Y, q)) - \tau(d(Y, p))|]$ (`eq:altmetricdef`). -/
def varAbsDist (τ : ℝ → ℝ) (P : Measure Ω) (Y : Ω → Q) (q p : Q) : ℝ :=
  ∫ ω, |τ (dist (Y ω) q) - τ (dist (Y ω) p)| ∂P

/-- Definitional equality for `varAbsDist`. -/
lemma varAbsDist_def (τ : ℝ → ℝ) (P : Measure Ω) (Y : Ω → Q) (q p : Q) :
    varAbsDist τ P Y q p = ∫ ω, |τ (dist (Y ω) q) - τ (dist (Y ω) p)| ∂P := by
  rw [varAbsDist]

/-- Proposition `prp:moment` (ii) (a): nonnegativity of $D(q, p)$. -/
lemma varAbsDist_nonneg (τ : ℝ → ℝ) (P : Measure Ω) (Y : Ω → Q) (q p : Q) :
    0 ≤ varAbsDist τ P Y q p := by
  rw [varAbsDist_def]
  exact integral_nonneg fun ω ↦ abs_nonneg _

/-- Proposition `prp:moment` (ii) (b): $D(q, q) = 0$. -/
@[simp]
lemma varAbsDist_self (τ : ℝ → ℝ) (P : Measure Ω) (Y : Ω → Q) (q : Q) :
    varAbsDist τ P Y q q = 0 := by
  simp [varAbsDist_def]

/-- Proposition `prp:moment` (ii) (c): symmetry $D(q, p) = D(p, q)$. -/
lemma varAbsDist_comm (τ : ℝ → ℝ) (P : Measure Ω) (Y : Ω → Q) (q p : Q) :
    varAbsDist τ P Y q p = varAbsDist τ P Y p q := by
  simp only [varAbsDist_def, abs_sub_comm]

/-- Control of $|V(p, q)|$ by $D(q, p)$. -/
theorem abs_varFunctional_le_varAbsDist (τ : ℝ → ℝ) (P : Measure Ω) (Y : Ω → Q) (p q : Q) :
    |varFunctional τ P Y p q| ≤ varAbsDist τ P Y q p := by
  rw [varFunctional_def, varAbsDist_def]
  exact abs_integral_le_integral_abs

end VarAbsDistBasic

private lemma abs_tau_dist_sub_le_pointwise {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsClassS τ) (o q p y : Q) :
    |τ (dist y q) - τ (dist y p)| ≤
      dist q p * (tauDeriv τ (dist y o) + tauDeriv τ ((dist q o + dist p o) / 2)) := by
  have hcc := abs_sub_le_mul_tauDeriv_midpoint hτ (x := dist y q) (y := dist y p)
    dist_nonneg dist_nonneg
  have htri : |dist y q - dist y p| ≤ dist q p := by
    rw [dist_comm y q, dist_comm y p]
    exact abs_dist_sub_le q p y
  have hmid : (dist y q + dist y p) / 2 ≤ dist y o + (dist q o + dist p o) / 2 := by
    linarith [dist_triangle y o q, dist_triangle y o p, dist_comm o q, dist_comm o p]
  have h0 : 0 ≤ (dist y q + dist y p) / 2 :=
    div_nonneg (add_nonneg dist_nonneg dist_nonneg) zero_le_two
  have h1 : 0 ≤ (dist q o + dist p o) / 2 :=
    div_nonneg (add_nonneg dist_nonneg dist_nonneg) zero_le_two
  have hderiv : tauDeriv τ ((dist y q + dist y p) / 2) ≤
      tauDeriv τ (dist y o) + tauDeriv τ ((dist q o + dist p o) / 2) :=
    (tauDeriv_monotoneOn hτ (mem_Ici.2 h0) (mem_Ici.2 (add_nonneg dist_nonneg h1))
      hmid).trans (tauDeriv_add_le hτ dist_nonneg h1)
  exact hcc.trans (mul_le_mul htri hderiv (tauDeriv_nonneg hτ _ (mem_Ici.2 h0)) dist_nonneg)

section VarAbsDistProps

variable {Ω Q : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} {τ : ℝ → ℝ} {o : Q}

/-- Integrability of $\omega \mapsto \tau(d(Y(\omega), q)) - \tau(d(Y(\omega), p))$ whenever
$\mathbb{E}[\tau'(d(Y, o))] < \infty$. -/
theorem integrable_tau_dist_sub (hY : Measurable Y) (hτ : IsClassS τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) (q p : Q) :
    Integrable (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) p)) P := by
  have hmeas : Measurable (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) p)) :=
    (measurable_tau_dist hY hτ q).sub (measurable_tau_dist hY hτ p)
  have hdom : Integrable (fun ω ↦
      dist q p * (tauDeriv τ (dist (Y ω) o) + tauDeriv τ ((dist q o + dist p o) / 2))) P :=
    (hint.add (integrable_const _)).const_mul (dist q p)
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  exact (Real.norm_eq_abs _).le.trans (abs_tau_dist_sub_le_pointwise hτ o q p (Y ω))

/-- Integrability of $\omega \mapsto |\tau(d(Y(\omega), q)) - \tau(d(Y(\omega), p))|$ whenever
$\mathbb{E}[\tau'(d(Y, o))] < \infty$. -/
theorem integrable_abs_tau_dist_sub (hY : Measurable Y) (hτ : IsClassS τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) (q p : Q) :
    Integrable (fun ω ↦ |τ (dist (Y ω) q) - τ (dist (Y ω) p)|) P :=
  (integrable_tau_dist_sub hY hτ hint q p).abs

/-- Proposition `prp:moment` (ii), upper bound (`eq:altmetricbound`):
$D(q, p) \le d(q, p) (\mathbb{E}[\tau'(d(Y, o))] + \tau'((d(q, o) + d(p, o)) / 2))$. -/
theorem varAbsDist_le (hY : Measurable Y) (hτ : IsClassS τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) (q p : Q) :
    varAbsDist τ P Y q p ≤
      dist q p * ((∫ ω, tauDeriv τ (dist (Y ω) o) ∂P) +
        tauDeriv τ ((dist q o + dist p o) / 2)) := by
  rw [varAbsDist_def]
  have hint_abs := integrable_abs_tau_dist_sub hY hτ hint q p
  have hint_c : Integrable (fun _ : Ω ↦ tauDeriv τ ((dist q o + dist p o) / 2)) P :=
    integrable_const _
  have him := integral_mono hint_abs ((hint.add hint_c).const_mul (dist q p))
    (fun ω ↦ abs_tau_dist_sub_le_pointwise hτ o q p (Y ω))
  simp only [Pi.add_apply] at him
  rw [integral_const_mul, integral_add hint hint_c, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at him
  exact him

/-- Proposition `prp:moment` (ii) (d): triangle inequality for $D$. -/
theorem varAbsDist_triangle (hY : Measurable Y) (hτ : IsClassS τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) (q z p : Q) :
    varAbsDist τ P Y q p ≤ varAbsDist τ P Y q z + varAbsDist τ P Y z p := by
  simp only [varAbsDist_def]
  have h1 := integrable_abs_tau_dist_sub hY hτ hint q p
  have h2 := integrable_abs_tau_dist_sub hY hτ hint q z
  have h3 := integrable_abs_tau_dist_sub hY hτ hint z p
  rw [← integral_add h2 h3]
  exact integral_mono h1 (h2.add h3) fun ω ↦ abs_sub_le _ _ _

/-- Control of $|V(r, q) - V(r, p)|$ by $D(q, p)$. -/
theorem abs_varFunctional_sub_le_varAbsDist (hY : Measurable Y) (hτ : IsClassS τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) (r q p : Q) :
    |varFunctional τ P Y r q - varFunctional τ P Y r p| ≤ varAbsDist τ P Y q p := by
  have hsub : varFunctional τ P Y r q - varFunctional τ P Y r p = varFunctional τ P Y p q := by
    simp only [varFunctional_def]
    rw [← integral_sub (integrable_tau_dist_sub hY hτ hint q r)
      (integrable_tau_dist_sub hY hτ hint p r)]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    ring
  rw [hsub]
  exact abs_varFunctional_le_varAbsDist τ P Y p q

/-- Proposition `prp:moment` (iii), explicit Lipschitz constant on $B(o, r)$:
$D(q, p) \le (\mathbb{E}[\tau'(d(Y, o))] + \tau'(r)) \, d(q, p)$. -/
theorem varAbsDist_le_ball (hY : Measurable Y) (hτ : IsClassS τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) {r : ℝ} (hr : 0 < r) :
    ∀ q ∈ Metric.ball o r, ∀ p ∈ Metric.ball o r,
      varAbsDist τ P Y q p ≤
        ((∫ ω, tauDeriv τ (dist (Y ω) o) ∂P) + tauDeriv τ r) * dist q p := by
  intro q hq p hp
  have hq' : dist q o < r := Metric.mem_ball.1 hq
  have hp' : dist p o < r := Metric.mem_ball.1 hp
  have hmid : (dist q o + dist p o) / 2 ≤ r := by linarith
  have h0 : 0 ≤ (dist q o + dist p o) / 2 :=
    div_nonneg (add_nonneg dist_nonneg dist_nonneg) zero_le_two
  have hderiv : tauDeriv τ ((dist q o + dist p o) / 2) ≤ tauDeriv τ r :=
    tauDeriv_monotoneOn hτ (mem_Ici.2 h0) (mem_Ici.2 hr.le) hmid
  have hle := varAbsDist_le hY hτ hint q p
  calc varAbsDist τ P Y q p
      ≤ dist q p * ((∫ ω, tauDeriv τ (dist (Y ω) o) ∂P) +
          tauDeriv τ ((dist q o + dist p o) / 2)) := hle
    _ ≤ dist q p * ((∫ ω, tauDeriv τ (dist (Y ω) o) ∂P) + tauDeriv τ r) := by
        gcongr
    _ = ((∫ ω, tauDeriv τ (dist (Y ω) o) ∂P) + tauDeriv τ r) * dist q p := mul_comm _ _

/-- Proposition `prp:moment` (iii), existential positive Lipschitz constant on $B(o, r)$. -/
theorem exists_pos_varAbsDist_le_ball (hY : Measurable Y) (hτ : IsClassS τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Metric.ball o r, ∀ p ∈ Metric.ball o r,
      varAbsDist τ P Y q p ≤ C * dist q p := by
  refine ⟨(∫ ω, tauDeriv τ (dist (Y ω) o) ∂P) + tauDeriv τ r + 1, ?_, fun q hq p hp ↦ ?_⟩
  · have h1 : 0 ≤ ∫ ω, tauDeriv τ (dist (Y ω) o) ∂P :=
      integral_nonneg fun ω ↦ tauDeriv_nonneg hτ _ (mem_Ici.2 dist_nonneg)
    have h2 : 0 ≤ tauDeriv τ r := tauDeriv_nonneg hτ r (mem_Ici.2 hr.le)
    linarith
  · have hball := varAbsDist_le_ball hY hτ hint hr q hq p hp
    nlinarith [dist_nonneg (x := q) (y := p)]

end VarAbsDistProps

end MomentAndAltMetric

/-! ### General metric-space upper and lower bounds (`lmm:generalBound`) -/

section GeneralBound

variable {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} {τ : ℝ → ℝ} {o : Q}

/-- Integrability of $y \mapsto \tau'(c + d(y, p))$ for $c \ge 0$ when $\tau'(d(Y, o))$ is
integrable. -/
lemma integrable_tauDeriv_add_const (hY : Measurable Y) (hτ : IsClassS τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) {c : ℝ} (hc : 0 ≤ c) (p : Q) :
    Integrable (fun ω ↦ tauDeriv τ (c + dist (Y ω) p)) P := by
  have hint_p := (integrable_tauDeriv_iff hY hτ o).1 hint p
  have hmeas := measurable_tauDeriv_add_dist hY hτ hc p
  refine Integrable.mono' ((integrable_const (tauDeriv τ c)).add hint_p)
    hmeas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  have hnn : 0 ≤ tauDeriv τ (c + dist (Y ω) p) :=
    tauDeriv_nonneg hτ _ (mem_Ici.2 (add_nonneg hc dist_nonneg))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact tauDeriv_add_le hτ hc dist_nonneg

/-- Lemma `lmm:generalBound` (i): general upper bound on the variance functional via tail
threshold $s \ge 0$. -/
theorem varFunctional_le_upper (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) (q p : Q) {s : ℝ} (hs : 0 ≤ s) :
    varFunctional τ P Y p q ≤
      dist q p * (∫ ω in {ω | s ≤ dist (Y ω) p},
          tauDeriv τ (dist q p / 2 + dist (Y ω) p) ∂P) +
        τ (dist p q + s) * P.real {ω | dist (Y ω) p < s} := by
  let S₁ : Set Ω := {ω | s ≤ dist (Y ω) p}
  let S₂ : Set Ω := {ω | dist (Y ω) p < s}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_const
    ((measurable_dist_const p).comp hY)
  have hS₂_eq : S₂ = S₁ᶜ := by ext ω; simp [S₁, S₂]
  have hint_diff := integrable_tau_dist_sub hY hτ.toIsClassS hint q p
  have hint_rhs₁ : Integrable (fun ω ↦ dist q p * tauDeriv τ (dist q p / 2 + dist (Y ω) p)) P :=
    (integrable_tauDeriv_add_const hY hτ.toIsClassS hint
      (div_nonneg dist_nonneg zero_le_two) p).const_mul (dist q p)
  have hint_rhs₂ : Integrable (fun _ : Ω ↦ τ (dist p q + s)) P := integrable_const _
  have hle₂ : ∀ ω ∈ S₂, τ (dist (Y ω) q) - τ (dist (Y ω) p) ≤ τ (dist p q + s) := fun ω hω ↦ by
    have hYp_nonneg : 0 ≤ τ (dist (Y ω) p) := tau_nonneg hτ dist_nonneg
    have hdist : dist (Y ω) q ≤ dist p q + s := by
      linarith [dist_triangle (Y ω) p q, show dist (Y ω) p < s from hω]
    have hYq_le : τ (dist (Y ω) q) ≤ τ (dist p q + s) :=
      hτ.mono (mem_Ici.2 dist_nonneg) (mem_Ici.2 (add_nonneg dist_nonneg hs)) hdist
    linarith
  have hm₁ := setIntegral_mono_on hint_diff.integrableOn hint_rhs₁.integrableOn hS₁
    fun ω _ ↦ tau_dist_sub_le_mul_tauDeriv_midpoint hτ.toIsClassS q p (Y ω)
  have hm₂ := setIntegral_mono_on hint_diff.integrableOn hint_rhs₂.integrableOn hS₁.compl
    (by simpa only [← hS₂_eq] using hle₂)
  rw [integral_const_mul] at hm₁
  rw [setIntegral_const, smul_eq_mul, mul_comm,
    show P.real S₁ᶜ = P.real {ω | dist (Y ω) p < s} from congrArg P.real hS₂_eq.symm] at hm₂
  dsimp only [S₁] at hm₁
  rw [varFunctional_def, ← integral_add_compl hS₁ hint_diff]
  exact add_le_add hm₁ hm₂

/-- Lemma `lmm:generalBound` (ii): localized upper bound for $d(q, p) \le s$ with $s > 0$. -/
theorem varFunctional_le_upper_near (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) {q p : Q} {s : ℝ}
    (hqs : dist q p ≤ s) (hs : 0 < s) :
    varFunctional τ P Y p q ≤
      P.real {ω | Y ω = p} * τ (dist q p) +
        (3 / 2 : ℝ) * dist q p * tauDeriv τ s * P.real {ω | dist (Y ω) p ∈ Ioo 0 s} +
        dist q p * (dist q p / (2 * s) + 1) *
          (∫ ω in {ω | s ≤ dist (Y ω) p}, tauDeriv τ (dist (Y ω) p) ∂P) := by
  let A₀ : Set Ω := {ω | Y ω = p}
  let A₁ : Set Ω := {ω | dist (Y ω) p ∈ Ioo 0 s}
  let A₂ : Set Ω := {ω | s ≤ dist (Y ω) p}
  have hA₀ : MeasurableSet A₀ := hY (measurableSet_singleton p)
  have hA₁ : MeasurableSet A₁ := ((measurable_dist_const p).comp hY) measurableSet_Ioo
  have hA₂ : MeasurableSet A₂ :=
    measurableSet_le measurable_const ((measurable_dist_const p).comp hY)
  have hcompl : A₀ᶜ = A₁ ∪ A₂ := by
    ext ω
    simp only [A₀, A₁, A₂, mem_compl_iff, mem_ofPred_eq, mem_union, mem_Ioo, ← dist_pos]
    rcases lt_or_ge (dist (Y ω) p) s with hlt | hge
    · exact ⟨fun hp ↦ Or.inl ⟨hp, hlt⟩, fun h ↦ h.elim And.left fun h2 ↦ hs.trans_le h2⟩
    · exact ⟨fun _ ↦ Or.inr hge, fun _ ↦ hs.trans_le hge⟩
  have hdisj₂ : Disjoint A₁ A₂ := Set.disjoint_left.2 fun ω h1 h2 ↦
    not_lt_of_ge h2 h1.2
  have hint_diff := integrable_tau_dist_sub hY hτ.toIsClassS hint q p
  have hint_p := (integrable_tauDeriv_iff hY hτ.toIsClassS o).1 hint p
  have hsplit : varFunctional τ P Y p q =
      (∫ ω in A₀, (τ (dist (Y ω) q) - τ (dist (Y ω) p)) ∂P) +
      ((∫ ω in A₁, (τ (dist (Y ω) q) - τ (dist (Y ω) p)) ∂P) +
        ∫ ω in A₂, (τ (dist (Y ω) q) - τ (dist (Y ω) p)) ∂P) := by
    rw [varFunctional_def, ← integral_add_compl hA₀ hint_diff, hcompl,
      setIntegral_union hdisj₂ hA₂ hint_diff.integrableOn hint_diff.integrableOn]
  have hpiece₀ : (∫ ω in A₀, (τ (dist (Y ω) q) - τ (dist (Y ω) p)) ∂P) =
      P.real A₀ * τ (dist q p) := by
    have hcon : EqOn (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) p)) (fun _ ↦ τ (dist q p)) A₀ :=
      fun ω (hω : Y ω = p) ↦ by
        dsimp only; rw [hω, dist_self, hτ.map_zero, sub_zero, dist_comm]
    rw [setIntegral_congr_fun hA₀ hcon, setIntegral_const, smul_eq_mul]
  have hpiece₁ : (∫ ω in A₁, (τ (dist (Y ω) q) - τ (dist (Y ω) p)) ∂P) ≤
      (3 / 2 : ℝ) * dist q p * tauDeriv τ s * P.real A₁ := by
    have hle₁ : ∀ ω ∈ A₁, τ (dist (Y ω) q) - τ (dist (Y ω) p) ≤
        (3 / 2 : ℝ) * dist q p * tauDeriv τ s := fun ω hω ↦ by
      have harg : dist q p / 2 + dist (Y ω) p ≤ (3 / 2 : ℝ) * s := by linarith [hqs, hω.2]
      have h0 : 0 ≤ dist q p / 2 + dist (Y ω) p :=
        add_nonneg (div_nonneg dist_nonneg zero_le_two) dist_nonneg
      have h1 : tauDeriv τ (dist q p / 2 + dist (Y ω) p) ≤ tauDeriv τ ((3 / 2 : ℝ) * s) :=
        tauDeriv_monotoneOn hτ.toIsClassS (mem_Ici.2 h0) (mem_Ici.2 (by positivity)) harg
      have h2 : tauDeriv τ ((3 / 2 : ℝ) * s) ≤ (3 / 2 : ℝ) * tauDeriv τ s :=
        tauDeriv_smul_le_of_one_le hτ.toIsClassS (by norm_num) hs.le
      have h3 := (tau_dist_sub_le_mul_tauDeriv_midpoint hτ.toIsClassS q p (Y ω)).trans
        (mul_le_mul_of_nonneg_left (h1.trans h2) dist_nonneg)
      linarith
    have hm := setIntegral_mono_on hint_diff.integrableOn (integrable_const _).integrableOn hA₁ hle₁
    rw [setIntegral_const, smul_eq_mul] at hm
    linarith
  have hpiece₂ : (∫ ω in A₂, (τ (dist (Y ω) q) - τ (dist (Y ω) p)) ∂P) ≤
      dist q p * (dist q p / (2 * s) + 1) * (∫ ω in A₂, tauDeriv τ (dist (Y ω) p) ∂P) := by
    have hle₂ : ∀ ω ∈ A₂, τ (dist (Y ω) q) - τ (dist (Y ω) p) ≤
        dist q p * (dist q p / (2 * s) + 1) * tauDeriv τ (dist (Y ω) p) := fun ω hω ↦ by
      have hωs : s ≤ dist (Y ω) p := hω
      have hYp_pos : 0 < dist (Y ω) p := hs.trans_le hωs
      have harg : dist q p / 2 + dist (Y ω) p ≤ (dist q p / (2 * s) + 1) * dist (Y ω) p := by
        have hdiv : dist q p / (2 * dist (Y ω) p) ≤ dist q p / (2 * s) :=
          div_le_div_of_nonneg_left dist_nonneg (by positivity) (by linarith)
        have hmul : (dist q p / (2 * dist (Y ω) p) + 1) * dist (Y ω) p ≤
            (dist q p / (2 * s) + 1) * dist (Y ω) p :=
          mul_le_mul_of_nonneg_right (by gcongr) hYp_pos.le
        have heq : (dist q p / (2 * dist (Y ω) p) + 1) * dist (Y ω) p =
            dist q p / 2 + dist (Y ω) p := by
          field_simp [hYp_pos.ne']
        linarith
      have h0 : 0 ≤ dist q p / 2 + dist (Y ω) p :=
        add_nonneg (div_nonneg dist_nonneg zero_le_two) dist_nonneg
      have ha : 1 ≤ dist q p / (2 * s) + 1 := by
        linarith [div_nonneg (dist_nonneg (x := q) (y := p)) (by positivity : (0 : ℝ) ≤ 2 * s)]
      have h1 : tauDeriv τ (dist q p / 2 + dist (Y ω) p) ≤
          tauDeriv τ ((dist q p / (2 * s) + 1) * dist (Y ω) p) :=
        tauDeriv_monotoneOn hτ.toIsClassS (mem_Ici.2 h0)
          (mem_Ici.2 (mul_nonneg (by positivity) hYp_pos.le)) harg
      have h2 : tauDeriv τ ((dist q p / (2 * s) + 1) * dist (Y ω) p) ≤
          (dist q p / (2 * s) + 1) * tauDeriv τ (dist (Y ω) p) :=
        tauDeriv_smul_le_of_one_le hτ.toIsClassS ha dist_nonneg
      have h3 := (tau_dist_sub_le_mul_tauDeriv_midpoint hτ.toIsClassS q p (Y ω)).trans
        (mul_le_mul_of_nonneg_left (h1.trans h2) dist_nonneg)
      linarith
    have hm := setIntegral_mono_on hint_diff.integrableOn
      (hint_p.const_mul (dist q p * (dist q p / (2 * s) + 1))).integrableOn hA₂ hle₂
    rw [integral_const_mul] at hm
    exact hm
  dsimp only [A₀, A₁, A₂] at hpiece₀ hpiece₁ hpiece₂
  linarith

/-- Lemma `lmm:generalBound` (iii): general lower bound on the variance functional for
$0 \le s \le d(q, p)$. -/
theorem varFunctional_ge_lower (hY : Measurable Y) (hτ : IsClassS0Plus τ)
    (hint : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) o)) P) (q p : Q) {s : ℝ}
    (hs : 0 ≤ s) (hsq : s ≤ dist q p) :
    (∫ ω in {ω | s ≤ dist (Y ω) p},
        (τ (dist q p) - 2 * dist q p * tauDeriv τ (dist (Y ω) p)) ∂P) +
      (τ (dist q p - s) - τ s) * P.real {ω | dist (Y ω) p < s} ≤
      varFunctional τ P Y p q := by
  let S₁ : Set Ω := {ω | s ≤ dist (Y ω) p}
  let S₂ : Set Ω := {ω | dist (Y ω) p < s}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_const
    ((measurable_dist_const p).comp hY)
  have hS₂_eq : S₂ = S₁ᶜ := by ext ω; simp [S₁, S₂]
  have hint_diff := integrable_tau_dist_sub hY hτ.toIsClassS hint q p
  have hint_p := (integrable_tauDeriv_iff hY hτ.toIsClassS o).1 hint p
  have hint_lhs₁ : Integrable (fun ω ↦ τ (dist q p) - 2 * dist q p * tauDeriv τ (dist (Y ω) p)) P :=
    (integrable_const _).sub (hint_p.const_mul _)
  have hint_lhs₂ : Integrable (fun _ : Ω ↦ τ (dist q p - s) - τ s) P := integrable_const _
  have hle₁ : ∀ ω ∈ S₁, τ (dist q p) - 2 * dist q p * tauDeriv τ (dist (Y ω) p) ≤
      τ (dist (Y ω) q) - τ (dist (Y ω) p) := fun ω _ ↦ by
    have hlow := tau_add_le_tau_abs_sub_add hτ (x := dist (Y ω) p) (y := dist q p)
      dist_nonneg dist_nonneg
    have htri : |dist (Y ω) p - dist q p| ≤ dist (Y ω) q := by
      rw [abs_sub_le_iff]
      constructor
      · linarith [dist_triangle (Y ω) q p]
      · linarith [dist_triangle q (Y ω) p, dist_comm q (Y ω)]
    have hmono := hτ.mono (mem_Ici.2 (abs_nonneg _)) (mem_Ici.2 dist_nonneg) htri
    linarith
  have hle₂ : ∀ ω ∈ S₂, τ (dist q p - s) - τ s ≤
      τ (dist (Y ω) q) - τ (dist (Y ω) p) := fun ω hω ↦ by
    have hdist1 : dist q p - s ≤ dist (Y ω) q := by
      linarith [dist_triangle q (Y ω) p, dist_comm q (Y ω), show dist (Y ω) p < s from hω]
    have h1 := hτ.mono (mem_Ici.2 (sub_nonneg.2 hsq)) (mem_Ici.2 dist_nonneg) hdist1
    have h2 := hτ.mono (mem_Ici.2 dist_nonneg) (mem_Ici.2 hs) (show dist (Y ω) p ≤ s from hω.le)
    linarith
  have hm₁ := setIntegral_mono_on hint_lhs₁.integrableOn hint_diff.integrableOn hS₁ hle₁
  have hm₂ := setIntegral_mono_on hint_lhs₂.integrableOn hint_diff.integrableOn hS₁.compl
    (by simpa only [← hS₂_eq] using hle₂)
  rw [setIntegral_const, smul_eq_mul, mul_comm,
    show P.real S₁ᶜ = P.real {ω | dist (Y ω) p < s} from congrArg P.real hS₂_eq.symm] at hm₂
  dsimp only [S₁] at hm₁
  rw [varFunctional_def, ← integral_add_compl hS₁ hint_diff]
  exact add_le_add hm₁ hm₂

end GeneralBound

end

end Papers.arxiv_2310_13668
