module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Helffer, "Stability estimates for
   semigroups in the Banach case", arXiv:2303.09320, https://arxiv.org/abs/2303.09320, DOI:
   https://doi.org/10.1007/s00028-024-00958-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Duhamel
public import TauCeti.Analysis.Semigroups.Resolvent.Complex

import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Weighted $L^p$ Spaces and Forward Duhamel Convolution Operators

Exponentially weighted $L^p$ norms on intervals and $(0, \infty)$, the half-line Bochner space
$L^p_\omega(\mathbb{R}_+; B)$, the forward Duhamel convolution operator $\mathcal{K}^+$, its
operator norm $K_{\omega,p}$ and reciprocal stability radius $\hat{r}_p(\omega)$, and exponential
shift and time-rescaling laws for B. Helffer, *Stability estimates for semigroups in the Banach
case* (`main.tex`).

## Main declarations

* `Papers.arxiv_2303_09320.weightedHalfLineMeasure`,
  `Papers.arxiv_2303_09320.WeightedHalfLineLp`: the exponentially weighted Lebesgue measure
  $e^{-p \omega s}\,ds$ on $(0, \infty)$ and its Bochner $L^p$ space
  $L^p_\omega(\mathbb{R}_+; B) = e^{\omega \cdot} L^p(\mathbb{R}_+; B)$.
* `Papers.arxiv_2303_09320.weightedLpENorm`, `Papers.arxiv_2303_09320.weightedLpNorm`,
  `Papers.arxiv_2303_09320.expWeightedLpENorm`, `Papers.arxiv_2303_09320.expWeightedLpNorm`:
  general and exponentially weighted $L^p(I)$ extended norms and real norms
  $\|u\|_{e^\phi L^p(I)} = \|e^{-\phi} u\|_{L^p(I)}$.
* `Papers.arxiv_2303_09320.duhamelConv`, `Papers.arxiv_2303_09320.duhamelENorm`,
  `Papers.arxiv_2303_09320.duhamelNorm`, `Papers.arxiv_2303_09320.duhamelRadius`: the forward
  Duhamel convolution $(\mathcal{K}^+ u)(t) = \int_0^t S(t - s) u(s)\,ds$, its extended and real
  operator norms $K_{\omega,p}$ on $L^p_\omega(\mathbb{R}_+; B)$, and its reciprocal stability
  radius $\hat{r}_p(\omega) = 1 / K_{\omega,p}$.
* `Papers.arxiv_2303_09320.timeScale`: time-rescaling $t \mapsto S(c t)$ of a $C_0$-semigroup,
  together with shift and rescaling invariance laws for $K_{\omega,p}$ and $\hat{r}_p(\omega)$.

## Source correspondence

* `main.tex`:
  - Lines 99–102, 291–294 — `weightedHalfLineMeasure`, `WeightedHalfLineLp`, `weightedLpENorm`,
    `weightedLpNorm`, `expWeightedLpENorm`, `expWeightedLpNorm`.
  - `\eqref{eq:K}`, `\eqref{eq:Ka}` (lines 104–110, 759–762, 849–871) — `duhamelConv`,
    `duhamelENorm`, `duhamelNorm`, `duhamelRadius`, `timeScale`, `duhamelRadius_expShift`,
    `duhamelRadius_timeScale`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_09320

/-! ### Section 1: Exponentially weighted $L^p$ norms and half-line Banach carrier -/

/-- Typeclass bridge promoting `Fact (1 ≤ p)` for a real exponent `p` to
`Fact (1 ≤ ENNReal.ofReal p)`. -/
scoped instance instFactOneLeOfRealOfFact (p : ℝ) [Fact (1 ≤ p)] :
    Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨ENNReal.one_le_ofReal.mpr Fact.out⟩

/-- Exponentially weighted Lebesgue measure $e^{-p \omega s}\,ds$ on $(0, \infty)$, chosen so that
the unweighted Bochner space $L^p(\mu_{\omega,p}; B)$ has norm
$\left(\int_0^\infty \|u(s)\|^p e^{-p \omega s}\,ds\right)^{1/p}$. -/
def weightedHalfLineMeasure (ω p : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun s ↦ ENNReal.ofReal (Real.exp (-(p * ω * s))))

/-- Equational unfolding of `weightedHalfLineMeasure`. -/
theorem weightedHalfLineMeasure_def (ω p : ℝ) : weightedHalfLineMeasure ω p =
    (volume.restrict (Ioi 0)).withDensity (fun s ↦ ENNReal.ofReal (Real.exp (-(p * ω * s)))) := by
  rw [weightedHalfLineMeasure]

/-- Exponentially weighted half-line Bochner space
$L^p_\omega(\mathbb{R}_+; B) = e^{\omega \cdot} L^p(\mathbb{R}_+; B)$. -/
abbrev WeightedHalfLineLp (B : Type*) [NormedAddCommGroup B] (ω p : ℝ) : Type _ :=
  MeasureTheory.Lp B (ENNReal.ofReal p) (weightedHalfLineMeasure ω p)

/-- Extended weighted $L^p$ norm $\|e^{-\phi} u\|_{L^p(I)}$ in $\mathbb{R}_{\ge 0}^\infty$. -/
def weightedLpENorm (φ : ℝ → ℝ) (p : ℝ) (I : Set ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℝ → E) : ℝ≥0∞ :=
  eLpNorm (fun s ↦ Real.exp (-φ s) • u s) (ENNReal.ofReal p) (volume.restrict I)

/-- Equational unfolding of `weightedLpENorm`. -/
theorem weightedLpENorm_def (φ : ℝ → ℝ) (p : ℝ) (I : Set ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℝ → E) : weightedLpENorm φ p I u =
      eLpNorm (fun s ↦ Real.exp (-φ s) • u s) (ENNReal.ofReal p) (volume.restrict I) := by
  rw [weightedLpENorm]

/-- Real-valued weighted $L^p$ norm $\|u\|_{e^\phi L^p(I)} = \|e^{-\phi} u\|_{L^p(I)}$. -/
def weightedLpNorm (φ : ℝ → ℝ) (p : ℝ) (I : Set ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℝ → E) : ℝ := (weightedLpENorm φ p I u).toReal

/-- Equational unfolding of `weightedLpNorm`. -/
theorem weightedLpNorm_def (φ : ℝ → ℝ) (p : ℝ) (I : Set ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℝ → E) : weightedLpNorm φ p I u = (weightedLpENorm φ p I u).toReal := by
  rw [weightedLpNorm]

/-- Extended exponentially weighted $L^p$ norm $\|e^{-\omega \cdot} u\|_{L^p(I)}$. -/
def expWeightedLpENorm (ω p : ℝ) (I : Set ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℝ → E) : ℝ≥0∞ := weightedLpENorm (fun s ↦ ω * s) p I u

/-- Equational unfolding of `expWeightedLpENorm`. -/
theorem expWeightedLpENorm_def (ω p : ℝ) (I : Set ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℝ → E) : expWeightedLpENorm ω p I u =
      eLpNorm (fun s ↦ Real.exp (-(ω * s)) • u s) (ENNReal.ofReal p) (volume.restrict I) := by
  rw [expWeightedLpENorm, weightedLpENorm]

/-- Real-valued exponentially weighted $L^p$ norm $\|u\|_{e^{\omega \cdot} L^p(I)}$. -/
def expWeightedLpNorm (ω p : ℝ) (I : Set ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℝ → E) : ℝ := (expWeightedLpENorm ω p I u).toReal

/-- Equational unfolding of `expWeightedLpNorm`. -/
theorem expWeightedLpNorm_def (ω p : ℝ) (I : Set ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℝ → E) :
    expWeightedLpNorm ω p I u = (expWeightedLpENorm ω p I u).toReal := by rw [expWeightedLpNorm]

@[simp] theorem weightedLpNorm_nonneg (φ : ℝ → ℝ) (p : ℝ) (I : Set ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℝ → E) : 0 ≤ weightedLpNorm φ p I u :=
  ENNReal.toReal_nonneg

@[simp] theorem expWeightedLpNorm_nonneg (ω p : ℝ) (I : Set ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℝ → E) : 0 ≤ expWeightedLpNorm ω p I u := ENNReal.toReal_nonneg

@[simp] theorem expWeightedLpENorm_zero_weight (p : ℝ) (I : Set ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℝ → E) :
    expWeightedLpENorm 0 p I u = eLpNorm u (ENNReal.ofReal p) (volume.restrict I) := by
  simp [expWeightedLpENorm_def]

@[simp] theorem expWeightedLpNorm_zero_weight (p : ℝ) (I : Set ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℝ → E) :
    expWeightedLpNorm 0 p I u = (eLpNorm u (ENNReal.ofReal p) (volume.restrict I)).toReal := by
  rw [expWeightedLpNorm_def, expWeightedLpENorm_zero_weight]

private lemma measurable_expWeightDensity (ω p : ℝ) :
    Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-(p * ω * s)))) := by fun_prop

private lemma aestronglyMeasurable_expSmul_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} (ω : ℝ) (u : ℝ → E) :
    AEStronglyMeasurable (fun s ↦ Real.exp (-(ω * s)) • u s) μ ↔ AEStronglyMeasurable u μ := by
  have hc1 : Continuous (fun s : ℝ ↦ Real.exp (ω * s)) :=
    Real.continuous_exp.comp ((continuous_const (y := ω)).mul continuous_id)
  have hc2 : Continuous (fun s : ℝ ↦ Real.exp (-(ω * s))) :=
    Real.continuous_exp.comp ((continuous_const (y := ω)).mul continuous_id).neg
  refine ⟨fun h ↦ ?_, fun h ↦ continuous_smul.comp_aestronglyMeasurable
    (hc2.aestronglyMeasurable.prodMk h)⟩
  have hinv : AEStronglyMeasurable (fun s ↦ Real.exp (ω * s) • (Real.exp (-(ω * s)) • u s)) μ :=
    continuous_smul.comp_aestronglyMeasurable (hc1.aestronglyMeasurable.prodMk h)
  exact hinv.congr (ae_of_all _ fun s ↦ by simp [smul_smul, ← Real.exp_add])

/-- `weightedHalfLineMeasure ω p` is absolutely continuous with respect to Lebesgue measure on
$(0, \infty)$. -/
theorem weightedHalfLineMeasure_absolutelyContinuous (ω p : ℝ) :
    weightedHalfLineMeasure ω p ≪ volume.restrict (Ioi 0) := withDensity_absolutelyContinuous _ _

/-- Lebesgue measure on $(0, \infty)$ is absolutely continuous with respect to
`weightedHalfLineMeasure ω p` since the exponential density is strictly positive everywhere. -/
theorem restrict_Ioi_absolutelyContinuous_weightedHalfLineMeasure (ω p : ℝ) :
    volume.restrict (Ioi 0) ≪ weightedHalfLineMeasure ω p := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [← compl_compl s, ← mem_ae_iff] at hs ⊢
  change ∀ᵐ x ∂_, x ∈ sᶜ at hs ⊢
  rw [weightedHalfLineMeasure_def, ae_withDensity_iff (measurable_expWeightDensity ω p)] at hs
  filter_upwards [hs] with x hx using hx (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

/-- Almost-everywhere equivalence of predicates under `weightedHalfLineMeasure ω p` and under
Lebesgue measure on $(0, \infty)$. -/
@[simp, grind =]
theorem ae_weightedHalfLineMeasure_iff {ω p : ℝ} {P : ℝ → Prop} :
    (∀ᵐ s ∂weightedHalfLineMeasure ω p, P s) ↔ ∀ᵐ s ∂volume.restrict (Ioi 0), P s :=
  ⟨fun h ↦ (restrict_Ioi_absolutelyContinuous_weightedHalfLineMeasure ω p).ae_le h,
    fun h ↦ (weightedHalfLineMeasure_absolutelyContinuous ω p).ae_le h⟩

/-- Almost-everywhere equality of functions under `weightedHalfLineMeasure ω p` and under Lebesgue
measure on $(0, \infty)$ coincide. -/
@[simp, grind =]
theorem ae_eq_weightedHalfLineMeasure_iff {α : Type*} {ω p : ℝ} {f g : ℝ → α} :
    f =ᵐ[weightedHalfLineMeasure ω p] g ↔ f =ᵐ[volume.restrict (Ioi 0)] g :=
  ae_weightedHalfLineMeasure_iff

/-- Strong $\mu$-almost-everywhere measurability into any normed group (without separability
assumptions) is equivalent for `weightedHalfLineMeasure ω p` and `volume.restrict (Ioi 0)`. -/
@[simp, grind =]
theorem aestronglyMeasurable_weightedHalfLineMeasure_iff {E : Type*} [NormedAddCommGroup E]
    {ω p : ℝ} {u : ℝ → E} : AEStronglyMeasurable u (weightedHalfLineMeasure ω p) ↔
      AEStronglyMeasurable u (volume.restrict (Ioi 0)) :=
  ⟨fun h ↦ h.mono_ac (restrict_Ioi_absolutelyContinuous_weightedHalfLineMeasure ω p),
    fun h ↦ h.mono_ac (weightedHalfLineMeasure_absolutelyContinuous ω p)⟩

/-- For $0 < p$, the `eLpNorm` with respect to `weightedHalfLineMeasure ω p` equals
`expWeightedLpENorm ω p (Ioi 0)`. -/
theorem eLpNorm_weightedHalfLineMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : ℝ) {p : ℝ} (hp : 0 < p) (u : ℝ → E) :
    eLpNorm u (ENNReal.ofReal p) (weightedHalfLineMeasure ω p) =
      expWeightedLpENorm ω p (Ioi 0) u := by
  rw [expWeightedLpENorm_def]
  by_cases hu : AEStronglyMeasurable u (volume.restrict (Ioi 0))
  · have hu_w : AEStronglyMeasurable u (weightedHalfLineMeasure ω p) :=
      aestronglyMeasurable_weightedHalfLineMeasure_iff.mpr hu
    have hu_smul := (aestronglyMeasurable_expSmul_iff ω u).mpr hu
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hu_w,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hu_smul,
      ENNReal.toReal_ofReal hp.le, weightedHalfLineMeasure_def,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_expWeightDensity ω p)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1
    refine lintegral_congr fun s ↦ ?_
    simp only [Pi.mul_apply, eNorm_smul, Real.eNorm_eq_ofReal (Real.exp_nonneg _),
      ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ← Real.exp_mul]
    have hexp : -(ω * s) * p = -(p * ω * s) := by ring
    rw [hexp]
  · rw [eLpNorm_of_not_aestronglyMeasurable
      (fun h ↦ hu (aestronglyMeasurable_weightedHalfLineMeasure_iff.mp h)),
      eLpNorm_of_not_aestronglyMeasurable
        (fun h ↦ hu ((aestronglyMeasurable_expSmul_iff ω u).mp h))]

/-- For $u \in L^p_\omega(\mathbb{R}_+; B)$ and $0 < p$, $\mathrm{ofReal}\,\|u\|$ equals
`expWeightedLpENorm ω p (Ioi 0) u`. -/
theorem ofReal_norm_weightedHalfLineLp_eq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ω p : ℝ} (hp : 0 < p) (u : WeightedHalfLineLp B ω p) :
    ENNReal.ofReal ‖u‖ = expWeightedLpENorm ω p (Ioi 0) u := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top u).ne,
    eLpNorm_weightedHalfLineMeasure_eq ω hp u]

/-- For $u \in L^p_\omega(\mathbb{R}_+; B)$ and $0 < p$, $\|u\|$ equals
`expWeightedLpNorm ω p (Ioi 0) u`. -/
theorem norm_weightedHalfLineLp_eq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ω p : ℝ} (hp : 0 < p) (u : WeightedHalfLineLp B ω p) :
    ‖u‖ = expWeightedLpNorm ω p (Ioi 0) u := by
  rw [Lp.norm_def, expWeightedLpNorm_def, eLpNorm_weightedHalfLineMeasure_eq ω hp u]

/-- Every function on $(0, \infty)$ with finite exponentially weighted $L^p$ norm ($1 \le p$) is
locally Bochner integrable on $(0, T)$ for all $T \in \mathbb{R}$. -/
theorem integrableOn_Ioo_of_expWeightedLpENorm_lt_top {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {ω p : ℝ} (hp : 1 ≤ p) {u : ℝ → B}
    (hu_lt : expWeightedLpENorm ω p (Ioi 0) u < ⊤) (T : ℝ) :
    IntegrableOn u (Ioo 0 T) volume := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty (not_lt.mpr hT)]
    exact integrableOn_empty
  · let v : ℝ → B := fun s ↦ Real.exp (-(ω * s)) • u s
    have hu_meas : AEStronglyMeasurable u (volume.restrict (Ioi 0)) :=
      (aestronglyMeasurable_expSmul_iff ω u).mp (aestronglyMeasurable_of_eLpNorm_ne_top hu_lt.ne)
    have hv_lp : MemLp v (ENNReal.ofReal p) (volume.restrict (Ioo 0 T)) :=
      (eLpNorm_mono_measure v (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).trans_lt hu_lt
    have hv_int : Integrable v (volume.restrict (Ioo 0 T)) :=
      hv_lp.integrable (ENNReal.one_le_ofReal.mpr hp)
    refine Integrable.mono' (hv_int.norm.const_mul (Real.exp (|ω| * T)))
      (hu_meas.mono_set Ioo_subset_Ioi_self) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
    have huv : u s = Real.exp (ω * s) • v s := by
      simp only [v, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    rw [huv, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    calc ω * s ≤ |ω * s| := le_abs_self _
      _ = |ω| * s := by rw [abs_mul, abs_of_pos hs.1]
      _ ≤ |ω| * T := mul_le_mul_of_nonneg_left hs.2.le (abs_nonneg ω)

/-- Finiteness of the exponentially weighted $L^p$ extended norm of $1 / m$ on $(0, a)$ for a
continuous positive function $m$ on $[0, a]$. -/
theorem expWeightedLpENorm_one_div_lt_top {ω p a : ℝ} {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 a)) (hm_pos : ∀ s ∈ Icc 0 a, 0 < m s) :
    expWeightedLpENorm (-ω) p (Ioo 0 a) (fun s ↦ 1 / m s) < ⊤ := by
  have hg_cont : ContinuousOn (fun s ↦ Real.exp (-(-ω * s)) • (1 / m s)) (Icc 0 a) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.smul
      (continuousOn_const.div hm_cont fun s hs ↦ (hm_pos s hs).ne')
  exact ContinuousOn.memLp_restrict_of_subset_isCompact hg_cont isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self (ENNReal.ofReal p)

/-- Integral representation of $\|1 / m\|_{e^{-\omega \cdot} L^p(0, a)}^p$ for $0 < p$ and
continuous positive $m$ on $[0, a]$. -/
theorem expWeightedLpNorm_one_div_rpow_eq_integral {ω p a : ℝ} (hp : 0 < p)
    {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Icc 0 a)) (hm_pos : ∀ s ∈ Icc 0 a, 0 < m s) :
    expWeightedLpNorm (-ω) p (Ioo 0 a) (fun s ↦ 1 / m s) ^ p =
      ∫ s in Ioo 0 a, Real.exp (p * ω * s) / m s ^ p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  let g : ℝ → ℝ := fun s ↦ Real.exp (-(-ω * s)) • (1 / m s)
  have hg_cont : ContinuousOn g (Icc 0 a) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.smul
      (continuousOn_const.div hm_cont fun s hs ↦ (hm_pos s hs).ne')
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 a)) :=
    (hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  let h : ℝ → ℝ := fun s ↦ Real.exp (p * ω * s) / m s ^ p
  have hh_cont : ContinuousOn h (Icc 0 a) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      (ContinuousOn.rpow_const hm_cont fun s hs ↦ Or.inl (hm_pos s hs).ne')
      fun s hs ↦ (Real.rpow_pos_of_pos (hm_pos s hs) p).ne'
  have hh_int : Integrable h (volume.restrict (Ioo 0 a)) :=
    (hh_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hh_nonneg : ∀ s ∈ Icc 0 a, 0 ≤ h s := fun s hs ↦
    div_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (hm_pos s hs).le p)
  have hlint : ∫⁻ s in Ioo 0 a, ‖g s‖ₑ ^ p = ENNReal.ofReal (∫ s in Ioo 0 a, h s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hh_int
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ hh_nonneg s (Ioo_subset_Icc_self hs))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hm_s : 0 < m s := hm_pos s (Ioo_subset_Icc_self hs)
    have hval : 0 ≤ g s :=
      mul_nonneg (Real.exp_nonneg _) (one_div_nonneg.mpr hm_s.le)
    rw [Real.eNorm_eq_ofReal hval, ENNReal.ofReal_rpow_of_nonneg hval hp.le]
    congr 1
    simp only [g, h, smul_eq_mul, mul_one_div,
      Real.div_rpow (Real.exp_nonneg _) hm_s.le, ← Real.exp_mul]
    ring_nf
  have hint_nonneg : 0 ≤ ∫ s in Ioo 0 a, h s :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦ hh_nonneg s (Ioo_subset_Icc_self hs)
  rw [expWeightedLpNorm_def, expWeightedLpENorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg_meas,
    ENNReal.toReal_ofReal hp.le, hlint,
    ENNReal.ofReal_rpow_of_nonneg hint_nonneg (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nonneg _),
    ← Real.rpow_mul hint_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Strict positivity of $\|1 / m\|_{e^{-\omega \cdot} L^p(0, a)}$ for $0 < a$, $0 < p$, and
continuous positive $m$ on $[0, a]$. -/
theorem expWeightedLpNorm_one_div_pos {ω p a : ℝ} (ha : 0 < a) (hp : 0 < p) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 a)) (hm_pos : ∀ s ∈ Icc 0 a, 0 < m s) :
    0 < expWeightedLpNorm (-ω) p (Ioo 0 a) (fun s ↦ 1 / m s) := by
  let h : ℝ → ℝ := fun s ↦ Real.exp (p * ω * s) / m s ^ p
  have hh_cont : ContinuousOn h (Icc 0 a) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      (ContinuousOn.rpow_const hm_cont fun s hs ↦ Or.inl (hm_pos s hs).ne')
      fun s hs ↦ (Real.rpow_pos_of_pos (hm_pos s hs) p).ne'
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha.le) hh_cont
  have hint_pos : 0 < ∫ s in Ioo 0 a, h s := by
    have hh_int : IntegrableOn h (Ioo 0 a) volume :=
      (hh_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    calc 0 < a * h s₀ :=
          mul_pos ha (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hm_pos s₀ hs₀) p))
      _ = ∫ _ in Ioo 0 a, h s₀ := by
          simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal ha.le]
      _ ≤ ∫ s in Ioo 0 a, h s :=
          setIntegral_mono_on (integrableOn_const (by simp)) hh_int measurableSet_Ioo fun s hs ↦
            hmin (Ioo_subset_Icc_self hs)
  rw [← expWeightedLpNorm_one_div_rpow_eq_integral hp hm_cont hm_pos] at hint_pos
  by_contra hle
  have hzero : expWeightedLpNorm (-ω) p (Ioo 0 a) (fun s ↦ 1 / m s) = 0 :=
    le_antisymm (not_lt.mp hle) (expWeightedLpNorm_nonneg _ _ _ _)
  rw [hzero, Real.zero_rpow hp.ne'] at hint_pos
  exact lt_irrefl 0 hint_pos

/-! ### Section 2: Forward Duhamel convolution, operator norm, radius, shift, and rescaling -/

section DuhamelDefs

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The forward Duhamel convolution $(\mathcal{K}^+ u)(t) = \int_{0}^t S(t - s) u(s)\,ds$ on
$(0, t)$, vanishing for $t \le 0$. -/
def duhamelConv (S : StronglyContinuousSemigroup B) (u : ℝ → B) (t : ℝ) : B :=
  ∫ s in Ioo 0 t, S.realOperator (t - s) (u s)

/-- Function-level unfolding of `duhamelConv`. -/
theorem duhamelConv_def (S : StronglyContinuousSemigroup B) (u : ℝ → B) :
    duhamelConv S u = fun t ↦ ∫ s in Ioo 0 t, S.realOperator (t - s) (u s) := by
  ext t; rw [duhamelConv]

/-- Pointwise evaluation of `duhamelConv`. -/
@[simp, grind =]
theorem duhamelConv_apply (S : StronglyContinuousSemigroup B) (u : ℝ → B) (t : ℝ) :
    duhamelConv S u t = ∫ s in Ioo 0 t, S.realOperator (t - s) (u s) := by rw [duhamelConv]

/-- `duhamelConv S u t` coincides with `S.duhamel u 0 t`. -/
theorem duhamelConv_eq_duhamel_zero (S : StronglyContinuousSemigroup B) (u : ℝ → B) (t : ℝ) :
    duhamelConv S u t = S.duhamel u 0 t := by
  rw [duhamelConv_apply, StronglyContinuousSemigroup.duhamel_apply, map_zero, zero_add,
    integral_Ioc_eq_integral_Ioo]

/-- For nonpositive times $t \le 0$, `duhamelConv S u t` vanishes. -/
theorem duhamelConv_of_nonpos (S : StronglyContinuousSemigroup B) (u : ℝ → B) {t : ℝ}
    (ht : t ≤ 0) : duhamelConv S u t = 0 := by
  rw [duhamelConv_apply, Ioo_eq_empty (not_lt.mpr ht), setIntegral_empty]

/-- At time $0$, `duhamelConv S u 0` vanishes. -/
theorem duhamelConv_zero_right (S : StronglyContinuousSemigroup B) (u : ℝ → B) :
    duhamelConv S u 0 = 0 := duhamelConv_of_nonpos S u le_rfl

/-- With zero forcing, `duhamelConv S 0 t` vanishes. -/
theorem duhamelConv_zero_left (S : StronglyContinuousSemigroup B) (t : ℝ) :
    duhamelConv S 0 t = 0 := by simp [duhamelConv_apply]

/-- Scalar homogeneity of `duhamelConv`. -/
theorem duhamelConv_smul (S : StronglyContinuousSemigroup B) (c : ℝ) (u : ℝ → B) (t : ℝ) :
    duhamelConv S (c • u) t = c • duhamelConv S u t := by
  simp only [duhamelConv_apply, Pi.smul_apply, map_smul]; exact integral_smul c _

/-- Pointwise agreement of `duhamelConv S u₁` and `duhamelConv S u₂` everywhere on $\mathbb{R}$
whenever $u_1 = u_2$ almost everywhere on $(0, \infty)$. -/
theorem duhamelConv_congr_ae (S : StronglyContinuousSemigroup B) {u₁ u₂ : ℝ → B}
    (h : u₁ =ᵐ[volume.restrict (Ioi 0)] u₂) (t : ℝ) : duhamelConv S u₁ t = duhamelConv S u₂ t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [duhamelConv_of_nonpos S u₁ ht, duhamelConv_of_nonpos S u₂ ht]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self h] with s hs
    rw [hs]

/-- Extended operator norm $K_{\omega, p} \in \mathbb{R}_{\ge 0}^\infty$ of $\mathcal{K}^+$ on
$L^p_\omega(\mathbb{R}_+; B)$. -/
def duhamelENorm (S : StronglyContinuousSemigroup B) (ω p : ℝ) : ℝ≥0∞ :=
  ⨆ u : WeightedHalfLineLp B ω p,
    eLpNorm (duhamelConv S u) (ENNReal.ofReal p) (weightedHalfLineMeasure ω p) / ENNReal.ofReal ‖u‖

/-- Equational unfolding of `duhamelENorm`. -/
theorem duhamelENorm_def (S : StronglyContinuousSemigroup B) (ω p : ℝ) :
    duhamelENorm S ω p = ⨆ u : WeightedHalfLineLp B ω p,
      eLpNorm (duhamelConv S u) (ENNReal.ofReal p) (weightedHalfLineMeasure ω p) /
        ENNReal.ofReal ‖u‖ := by rw [duhamelENorm]

/-- Real-valued operator norm $K_{\omega, p} = \|\mathcal{K}^+\|_{\mathcal{L}(L^p_\omega)}$. -/
def duhamelNorm (S : StronglyContinuousSemigroup B) (ω p : ℝ) : ℝ := (duhamelENorm S ω p).toReal

/-- Equational unfolding of `duhamelNorm`. -/
theorem duhamelNorm_def (S : StronglyContinuousSemigroup B) (ω p : ℝ) :
    duhamelNorm S ω p = (duhamelENorm S ω p).toReal := by rw [duhamelNorm]

/-- Reciprocal Duhamel stability radius $\hat{r}_p(\omega) = 1 / K_{\omega, p}$. -/
def duhamelRadius (S : StronglyContinuousSemigroup B) (ω p : ℝ) : ℝ :=
  (duhamelENorm S ω p)⁻¹.toReal

/-- Equational unfolding of `duhamelRadius`. -/
theorem duhamelRadius_def (S : StronglyContinuousSemigroup B) (ω p : ℝ) :
    duhamelRadius S ω p = (duhamelENorm S ω p)⁻¹.toReal := by rw [duhamelRadius]

@[simp] theorem duhamelNorm_nonneg (S : StronglyContinuousSemigroup B) (ω p : ℝ) :
    0 ≤ duhamelNorm S ω p := ENNReal.toReal_nonneg

@[simp] theorem duhamelRadius_nonneg (S : StronglyContinuousSemigroup B) (ω p : ℝ) :
    0 ≤ duhamelRadius S ω p := ENNReal.toReal_nonneg

/-- Reciprocal relation $\hat{r}_p(\omega) = 1 / K_{\omega, p}$. -/
theorem duhamelRadius_eq_one_div_duhamelNorm (S : StronglyContinuousSemigroup B) (ω p : ℝ) :
    duhamelRadius S ω p = 1 / duhamelNorm S ω p := by
  rw [duhamelRadius_def, duhamelNorm_def, ENNReal.toReal_inv, one_div]

/-- Reciprocal relation $K_{\omega, p} = 1 / \hat{r}_p(\omega)$. -/
theorem duhamelNorm_eq_one_div_duhamelRadius (S : StronglyContinuousSemigroup B) (ω p : ℝ) :
    duhamelNorm S ω p = 1 / duhamelRadius S ω p := by
  rw [duhamelRadius_eq_one_div_duhamelNorm, one_div_one_div]

/-- Upper-bound criterion for `duhamelENorm S ω p`. -/
theorem duhamelENorm_le_of_forall_le {S : StronglyContinuousSemigroup B} {ω p : ℝ} {C : ℝ≥0∞}
    (h : ∀ u : WeightedHalfLineLp B ω p,
      eLpNorm (duhamelConv S u) (ENNReal.ofReal p) (weightedHalfLineMeasure ω p) ≤
        C * ENNReal.ofReal ‖u‖) : duhamelENorm S ω p ≤ C := by
  rw [duhamelENorm_def]; exact iSup_le fun u ↦ ENNReal.div_le_of_le_mul (h u)

/-- Extended-norm operator bound on `WeightedHalfLineLp` for $0 < p$. -/
theorem eLpNorm_duhamelConv_weightedHalfLineLp_le (S : StronglyContinuousSemigroup B) (ω : ℝ)
    {p : ℝ} (hp : 0 < p) (u : WeightedHalfLineLp B ω p) :
    eLpNorm (duhamelConv S u) (ENNReal.ofReal p) (weightedHalfLineMeasure ω p) ≤
      duhamelENorm S ω p * ENNReal.ofReal ‖u‖ := by
  by_cases h0 : ENNReal.ofReal ‖u‖ = 0
  · have henorm : eLpNorm u (ENNReal.ofReal p) (weightedHalfLineMeasure ω p) = 0 := by
      rw [eLpNorm_weightedHalfLineMeasure_eq ω hp u, ← ofReal_norm_weightedHalfLineLp_eq hp u, h0]
    have hae : (u : ℝ → B) =ᵐ[volume.restrict (Ioi 0)] 0 :=
      ae_eq_weightedHalfLineMeasure_iff.mp
        ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp).ne').mp henorm)
    have hconv : duhamelConv S u = 0 := by
      ext t; rw [duhamelConv_congr_ae S hae t, duhamelConv_zero_left, Pi.zero_apply]
    simp [hconv]
  · calc eLpNorm (duhamelConv S u) (ENNReal.ofReal p) (weightedHalfLineMeasure ω p)
        = (eLpNorm (duhamelConv S u) (ENNReal.ofReal p) (weightedHalfLineMeasure ω p) /
            ENNReal.ofReal ‖u‖) * ENNReal.ofReal ‖u‖ :=
          (ENNReal.div_mul_cancel h0 ENNReal.ofReal_ne_top).symm
      _ ≤ duhamelENorm S ω p * ENNReal.ofReal ‖u‖ := by
          rw [duhamelENorm_def]
          exact mul_le_mul_left (le_iSup (fun v : WeightedHalfLineLp B ω p ↦
            eLpNorm (duhamelConv S v) (ENNReal.ofReal p) (weightedHalfLineMeasure ω p) /
              ENNReal.ofReal ‖v‖) u) _

/-- Function-level extended-norm bound
$\|\mathcal{K}^+ u\|_{L^p_\omega} \le K_{\omega, p} \|u\|_{L^p_\omega}$ for $0 < p$ and any
$u$ on $(0, \infty)$ with finite weighted $L^p$ norm. -/
theorem expWeightedLpENorm_duhamelConv_le (S : StronglyContinuousSemigroup B) (ω : ℝ) {p : ℝ}
    (hp : 0 < p) {u : ℝ → B} (hu_lt : expWeightedLpENorm ω p (Ioi 0) u < ⊤) :
    expWeightedLpENorm ω p (Ioi 0) (duhamelConv S u) ≤
      duhamelENorm S ω p * expWeightedLpENorm ω p (Ioi 0) u := by
  have hu_lp : MemLp u (ENNReal.ofReal p) (weightedHalfLineMeasure ω p) := by
    rwa [MemLp, eLpNorm_weightedHalfLineMeasure_eq ω hp u]
  let U : WeightedHalfLineLp B ω p := hu_lp.toLp u
  have hconv : duhamelConv S U = duhamelConv S u := by
    ext t
    exact duhamelConv_congr_ae S (ae_eq_weightedHalfLineMeasure_iff.mp hu_lp.coeFn_toLp) t
  have hnorm : ENNReal.ofReal ‖U‖ = expWeightedLpENorm ω p (Ioi 0) u := by
    rw [ofReal_norm_weightedHalfLineLp_eq hp U, ← eLpNorm_weightedHalfLineMeasure_eq ω hp U,
      ← eLpNorm_weightedHalfLineMeasure_eq ω hp u]
    exact eLpNorm_congr_ae hu_lp.coeFn_toLp
  rw [← eLpNorm_weightedHalfLineMeasure_eq ω hp (duhamelConv S u), ← hconv, ← hnorm]
  exact eLpNorm_duhamelConv_weightedHalfLineLp_le S ω hp U

/-- Real-valued function-level operator bound
$\|\mathcal{K}^+ u\|_{e^{\omega \cdot} L^p} \le K_{\omega, p} \|u\|_{e^{\omega \cdot} L^p}$
when $0 < p$ and $K_{\omega, p} < \infty$. -/
theorem expWeightedLpNorm_duhamelConv_le {S : StronglyContinuousSemigroup B} {ω p : ℝ}
    (hp : 0 < p) (hK : duhamelENorm S ω p ≠ ⊤) {u : ℝ → B}
    (hu_lt : expWeightedLpENorm ω p (Ioi 0) u < ⊤) :
    expWeightedLpNorm ω p (Ioi 0) (duhamelConv S u) ≤
      duhamelNorm S ω p * expWeightedLpNorm ω p (Ioi 0) u := by
  rw [expWeightedLpNorm_def, duhamelNorm_def, expWeightedLpNorm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hK hu_lt.ne)
    (expWeightedLpENorm_duhamelConv_le S ω hp hu_lt)

/-- Exponential-shift equivariance of `duhamelConv`: shifting $S$ by $\mu$ conjugates
$\mathcal{K}^+$ by pointwise multiplication by $e^{-\mu s}$. -/
theorem duhamelConv_expShift (S : StronglyContinuousSemigroup B) (μ : ℝ) (u : ℝ → B) :
    duhamelConv (S.expShift μ) (fun s ↦ Real.exp (-(μ * s)) • u s) =
      fun t ↦ Real.exp (-(μ * t)) • duhamelConv S u t := by
  ext t
  rcases le_or_gt t 0 with ht | ht
  · rw [duhamelConv_of_nonpos _ _ ht, duhamelConv_of_nonpos _ _ ht, smul_zero]
  · rw [duhamelConv_apply, duhamelConv_apply, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [S.expShift_realOperator_apply_of_nonneg μ (t - s) (sub_nonneg.mpr hs.2.le), map_smul,
      smul_smul, ← Real.exp_add]
    congr 2
    ring

private lemma duhamelENorm_expShift_sub_le (S : StronglyContinuousSemigroup B) (ω μ : ℝ) {p : ℝ}
    (hp : 0 < p) :
    duhamelENorm (S.expShift μ) (ω - μ) p ≤ duhamelENorm S ω p := by
  refine duhamelENorm_le_of_forall_le fun v ↦ ?_
  let u : ℝ → B := fun s ↦ Real.exp (μ * s) • v s
  have hu_enorm : expWeightedLpENorm ω p (Ioi 0) u = ENNReal.ofReal ‖v‖ := by
    rw [ofReal_norm_weightedHalfLineLp_eq hp v, expWeightedLpENorm_def, expWeightedLpENorm_def]
    refine eLpNorm_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [u, smul_smul, ← Real.exp_add]
    congr 2
    ring
  have hu_lt : expWeightedLpENorm ω p (Ioi 0) u < ⊤ := hu_enorm ▸ ENNReal.ofReal_lt_top
  have hconv : (v : ℝ → B) = fun s ↦ Real.exp (-(μ * s)) • u s := by
    ext s
    simp [u, smul_smul, ← Real.exp_add]
  rw [eLpNorm_weightedHalfLineMeasure_eq (ω - μ) hp _, hconv, duhamelConv_expShift S μ u]
  have hout : expWeightedLpENorm (ω - μ) p (Ioi 0)
      (fun t ↦ Real.exp (-(μ * t)) • duhamelConv S u t) =
        expWeightedLpENorm ω p (Ioi 0) (duhamelConv S u) := by
    rw [expWeightedLpENorm_def, expWeightedLpENorm_def]
    refine eLpNorm_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [smul_smul, ← Real.exp_add]
    congr 2
    ring
  rw [hout, ← hu_enorm]
  exact expWeightedLpENorm_duhamelConv_le S ω hp hu_lt

/-- General exponential-shift law for `duhamelENorm` ($0 < p$):
$K_{\omega - \mu, p}(e^{-\mu \cdot} S) = K_{\omega, p}(S)$. -/
theorem duhamelENorm_expShift_sub (S : StronglyContinuousSemigroup B) (ω μ : ℝ) {p : ℝ}
    (hp : 0 < p) :
    duhamelENorm (S.expShift μ) (ω - μ) p = duhamelENorm S ω p := by
  refine le_antisymm (duhamelENorm_expShift_sub_le S ω μ hp) ?_
  simpa [StronglyContinuousSemigroup.expShift_expShift] using
    duhamelENorm_expShift_sub_le (S.expShift μ) (ω - μ) (-μ) hp

/-- Exponential shift reduces weighted $L^p_\omega$ Duhamel norms to unweighted $L^p_0$ norms:
$K_{0, p}(e^{-\omega \cdot} S) = K_{\omega, p}(S)$ for $0 < p$. -/
theorem duhamelENorm_expShift (S : StronglyContinuousSemigroup B) (ω : ℝ) {p : ℝ} (hp : 0 < p) :
    duhamelENorm (S.expShift ω) 0 p = duhamelENorm S ω p := by
  simpa using duhamelENorm_expShift_sub S ω ω hp

/-- Real-valued Duhamel norm invariance under exponential shift for $0 < p$. -/
theorem duhamelNorm_expShift (S : StronglyContinuousSemigroup B) (ω : ℝ) {p : ℝ} (hp : 0 < p) :
    duhamelNorm (S.expShift ω) 0 p = duhamelNorm S ω p := by
  rw [duhamelNorm_def, duhamelNorm_def, duhamelENorm_expShift S ω hp]

/-- Duhamel stability radius invariance under exponential shift for $0 < p$. -/
theorem duhamelRadius_expShift (S : StronglyContinuousSemigroup B) (ω : ℝ) {p : ℝ} (hp : 0 < p) :
    duhamelRadius (S.expShift ω) 0 p = duhamelRadius S ω p := by
  rw [duhamelRadius_def, duhamelRadius_def, duhamelENorm_expShift S ω hp]

/-- Time-rescaling $t \mapsto S(c_+ t)$ of a strongly continuous semigroup $S$ (acting as
$t \mapsto S(c t)$ for $0 \le c$ and as the identity semigroup for $c \le 0$). -/
def timeScale (S : StronglyContinuousSemigroup B) (c : ℝ) : StronglyContinuousSemigroup B where
  toFun t := S (c.toNNReal * t)
  map_zero' := by simp
  map_add' s t := by simp [mul_add]
  continuousAt_zero' x :=
    (S.continuousAt_zero x).comp_of_eq (continuous_const.mul continuous_id).continuousAt
      (mul_zero _)

/-- Evaluation of `timeScale S c` at a nonnegative real time `t : ℝ≥0`. -/
@[simp, grind =]
theorem timeScale_apply (S : StronglyContinuousSemigroup B) (c : ℝ) (t : ℝ≥0) :
    timeScale S c t = S (c.toNNReal * t) := by
  rw [timeScale]; rfl

/-- Composition of two nonnegative time-rescalings multiplies the scaling factors. -/
theorem timeScale_timeScale (S : StronglyContinuousSemigroup B) {c d : ℝ} (hc : 0 ≤ c) :
    timeScale (timeScale S c) d = timeScale S (c * d) := by
  ext t x; simp [timeScale_apply, Real.toNNReal_mul hc, mul_assoc]

@[simp]
theorem timeScale_one (S : StronglyContinuousSemigroup B) : timeScale S 1 = S := by
  ext t x; simp [timeScale_apply]

/-- Real-time evaluation of `timeScale S c` for $0 \le c$, holding at all $t \in \mathbb{R}$. -/
theorem timeScale_realOperator (S : StronglyContinuousSemigroup B) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    (timeScale S c).realOperator t = S.realOperator (c * t) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def,
    timeScale_apply, Real.toNNReal_mul hc]

/-- Pointwise real-time evaluation of `timeScale S c` for $0 \le c$. -/
theorem timeScale_realOperator_apply (S : StronglyContinuousSemigroup B) {c : ℝ} (hc : 0 ≤ c)
    (t : ℝ) (x : B) : (timeScale S c).realOperator t x = S.realOperator (c * t) x := by
  rw [timeScale_realOperator S hc]

private lemma setLIntegral_Ioi_comp_mul_left {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi 0, g (c * s) = ENNReal.ofReal c⁻¹ * ∫⁻ r in Ioi 0, g r := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  have hind : ∫⁻ s in Ioi 0, g (c * s) = ∫⁻ s, (Ioi 0).indicator g (e s) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s ↦ ?_
    change (Ioi 0).indicator (fun r ↦ g (c * r)) s = (Ioi 0).indicator g (c * s)
    by_cases hs : 0 < s
    · rw [indicator_of_mem hs, indicator_of_mem (mul_pos hc hs)]
    · rw [indicator_of_notMem hs,
        indicator_of_notMem (fun hcs ↦ hs ((mul_pos_iff_of_pos_left hc).mp hcs))]
  rw [hind, ← lintegral_map_equiv ((Ioi 0).indicator g) e,
    show Measure.map e volume = Measure.map (c * ·) volume from rfl,
    Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc), lintegral_smul_measure,
    lintegral_indicator measurableSet_Ioi, smul_eq_mul]

private lemma expWeightedLpENorm_comp_mul_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (ω : ℝ) {p : ℝ} (hp : 0 < p) (u : ℝ → E) :
    expWeightedLpENorm (c * ω) p (Ioi 0) (fun s ↦ u (c * s)) =
      ENNReal.ofReal (c⁻¹ ^ (1 / p)) * expWeightedLpENorm ω p (Ioi 0) u := by
  have hmp_aux : ∀ {a : ℝ} (ha : 0 < a), MeasurePreserving (fun s : ℝ ↦ a * s)
      (volume.restrict (Ioi 0)) (ENNReal.ofReal a⁻¹ • volume.restrict (Ioi 0)) := fun {a} ha ↦ by
    refine ⟨measurable_const_mul a, ?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_const_mul a) hs, Measure.restrict_apply
      (hs.preimage (measurable_const_mul a)), smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    have hset : (fun x : ℝ ↦ a * x) ⁻¹' s ∩ Ioi 0 = (fun x : ℝ ↦ a * x) ⁻¹' (s ∩ Ioi 0) := by
      ext x
      simp [mul_pos_iff_of_pos_left ha]
    rw [hset, Real.volume_preimage_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha)]
  have hmeas_iff : AEStronglyMeasurable (fun s ↦ u (c * s)) (volume.restrict (Ioi 0)) ↔
      AEStronglyMeasurable u (volume.restrict (Ioi 0)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ (h.mono_ac (Measure.AbsolutelyContinuous.rfl.smul_left _))
      |>.comp_measurePreserving (hmp_aux hc)⟩
    refine ((h.mono_ac (Measure.AbsolutelyContinuous.rfl.smul_left _)).comp_measurePreserving
      (hmp_aux (inv_pos.mpr hc))).congr (ae_of_all _ fun r ↦ ?_)
    simp [mul_inv_cancel_left₀ hc.ne']
  rw [expWeightedLpENorm_def, expWeightedLpENorm_def]
  by_cases hu : AEStronglyMeasurable u (volume.restrict (Ioi 0))
  · have hu1 := (aestronglyMeasurable_expSmul_iff (c * ω) _).mpr (hmeas_iff.mpr hu)
    have hu2 := (aestronglyMeasurable_expSmul_iff ω u).mpr hu
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hu1,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hu2,
      ENNReal.toReal_ofReal hp.le]
    have hlint : (∫⁻ s in Ioi 0, ‖Real.exp (-(c * ω * s)) • u (c * s)‖ₑ ^ p) =
        ENNReal.ofReal c⁻¹ * ∫⁻ r in Ioi 0, ‖Real.exp (-(ω * r)) • u r‖ₑ ^ p := by
      rw [← setLIntegral_Ioi_comp_mul_left hc (fun r ↦ ‖Real.exp (-(ω * r)) • u r‖ₑ ^ p)]
      refine lintegral_congr fun s ↦ ?_
      have hexp : -(c * ω * s) = -(ω * (c * s)) := by ring
      rw [hexp]
    rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hc)]
  · rw [eLpNorm_of_not_aestronglyMeasurable
      (fun h ↦ hu (hmeas_iff.mp ((aestronglyMeasurable_expSmul_iff (c * ω) _).mp h))),
      eLpNorm_of_not_aestronglyMeasurable
        (fun h ↦ hu ((aestronglyMeasurable_expSmul_iff ω u).mp h)),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (inv_pos.mpr hc) _)).ne']

/-- Time-rescaling identity for `duhamelConv` when $0 < c$:
$(\mathcal{K}^+_{S(c \cdot)} u)(t) = c^{-1} (\mathcal{K}^+_S (u(c^{-1} \cdot)))(c t)$. -/
theorem duhamelConv_timeScale (S : StronglyContinuousSemigroup B) {c : ℝ} (hc : 0 < c)
    (u : ℝ → B) :
    duhamelConv (timeScale S c) u = fun t ↦ c⁻¹ • duhamelConv S (fun r ↦ u (c⁻¹ * r)) (c * t) := by
  ext t
  rcases le_or_gt t 0 with ht | ht
  · rw [duhamelConv_of_nonpos _ _ ht,
      duhamelConv_of_nonpos _ _ (mul_nonpos_of_nonneg_of_nonpos hc.le ht), smul_zero]
  · have hct : 0 ≤ c * t := mul_nonneg hc.le ht.le
    rw [duhamelConv_apply, duhamelConv_apply, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      ← intervalIntegral.integral_of_le hct]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun r ↦ S.realOperator (c * t - r) (u (c⁻¹ * r))) hc.ne' (a := 0) (b := t)
    rw [mul_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [timeScale_realOperator_apply S hc.le, mul_sub, inv_mul_cancel_left₀ hc.ne']

private lemma duhamelENorm_timeScale_le (S : StronglyContinuousSemigroup B) {c : ℝ} (hc : 0 < c)
    (ω : ℝ) {p : ℝ} (hp : 0 < p) :
    duhamelENorm (timeScale S c) (c * ω) p ≤ ENNReal.ofReal c⁻¹ * duhamelENorm S ω p := by
  refine duhamelENorm_le_of_forall_le fun u ↦ ?_
  let v : ℝ → B := fun r ↦ u (c⁻¹ * r)
  have hu_enorm : ENNReal.ofReal ‖u‖ =
      ENNReal.ofReal (c⁻¹ ^ (1 / p)) * expWeightedLpENorm ω p (Ioi 0) v := by
    rw [ofReal_norm_weightedHalfLineLp_eq hp u]
    have hvu : (u : ℝ → B) = fun s ↦ v (c * s) := by
      ext s
      simp [v, inv_mul_cancel_left₀ hc.ne']
    conv_lhs => rw [hvu]
    exact expWeightedLpENorm_comp_mul_left hc ω hp v
  have hpos_factor : 0 < ENNReal.ofReal (c⁻¹ ^ (1 / p)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (inv_pos.mpr hc) _)
  have hv_lt : expWeightedLpENorm ω p (Ioi 0) v < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have h1 := hu_enorm
    rw [htop, ENNReal.mul_top hpos_factor.ne'] at h1
    exact ENNReal.ofReal_ne_top h1
  rw [eLpNorm_weightedHalfLineMeasure_eq (c * ω) hp _, duhamelConv_timeScale S hc u]
  have hsmul_enorm :
      expWeightedLpENorm (c * ω) p (Ioi 0) (fun t ↦ c⁻¹ • duhamelConv S v (c * t)) =
        ENNReal.ofReal c⁻¹ *
          expWeightedLpENorm (c * ω) p (Ioi 0) (fun t ↦ duhamelConv S v (c * t)) := by
    rw [expWeightedLpENorm_def, expWeightedLpENorm_def]
    have heq : (fun s ↦ Real.exp (-(c * ω * s)) • c⁻¹ • duhamelConv S v (c * s)) =
        c⁻¹ • fun s ↦ Real.exp (-(c * ω * s)) • duhamelConv S v (c * s) := by
      ext s
      rw [Pi.smul_apply, smul_comm]
    rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hc.le)]
  rw [hsmul_enorm, expWeightedLpENorm_comp_mul_left hc ω hp (duhamelConv S v), hu_enorm]
  calc ENNReal.ofReal c⁻¹ *
        (ENNReal.ofReal (c⁻¹ ^ (1 / p)) * expWeightedLpENorm ω p (Ioi 0) (duhamelConv S v))
      ≤ ENNReal.ofReal c⁻¹ * (ENNReal.ofReal (c⁻¹ ^ (1 / p)) *
          (duhamelENorm S ω p * expWeightedLpENorm ω p (Ioi 0) v)) :=
        mul_le_mul_right (mul_le_mul_right (expWeightedLpENorm_duhamelConv_le S ω hp hv_lt) _) _
    _ = (ENNReal.ofReal c⁻¹ * duhamelENorm S ω p) *
          (ENNReal.ofReal (c⁻¹ ^ (1 / p)) * expWeightedLpENorm ω p (Ioi 0) v) := by ring

/-- Time-rescaling law for `duhamelENorm` ($0 < c$, $0 < p$):
$K_{c \omega, p}(S(c \cdot)) = c^{-1} K_{\omega, p}(S)$. -/
theorem duhamelENorm_timeScale (S : StronglyContinuousSemigroup B) {c : ℝ} (hc : 0 < c)
    (ω : ℝ) {p : ℝ} (hp : 0 < p) :
    duhamelENorm (timeScale S c) (c * ω) p = ENNReal.ofReal c⁻¹ * duhamelENorm S ω p := by
  refine le_antisymm (duhamelENorm_timeScale_le S hc ω hp) ?_
  have hinv := duhamelENorm_timeScale_le (timeScale S c) (inv_pos.mpr hc) (c * ω) hp
  rw [timeScale_timeScale S hc.le, mul_inv_cancel₀ hc.ne', timeScale_one,
    inv_mul_cancel_left₀ hc.ne', inv_inv] at hinv
  calc ENNReal.ofReal c⁻¹ * duhamelENorm S ω p
      ≤ ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * duhamelENorm (timeScale S c) (c * ω) p) :=
        mul_le_mul_right hinv _
    _ = (ENNReal.ofReal c⁻¹ * ENNReal.ofReal c) * duhamelENorm (timeScale S c) (c * ω) p := by
        rw [mul_assoc]
    _ = duhamelENorm (timeScale S c) (c * ω) p := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne',
          ENNReal.ofReal_one, one_mul]

/-- Time-rescaling law for the real Duhamel norm ($0 < c$, $0 < p$):
$K_{c \omega, p}(S(c \cdot)) = c^{-1} K_{\omega, p}(S)$. -/
theorem duhamelNorm_timeScale (S : StronglyContinuousSemigroup B) {c : ℝ} (hc : 0 < c)
    (ω : ℝ) {p : ℝ} (hp : 0 < p) :
    duhamelNorm (timeScale S c) (c * ω) p = c⁻¹ * duhamelNorm S ω p := by
  rw [duhamelNorm_def, duhamelNorm_def, duhamelENorm_timeScale S hc ω hp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le)]

/-- Time-rescaling law for the Duhamel stability radius ($0 < c$, $0 < p$):
$\hat{r}_p(c \omega; S(c \cdot)) = c \, \hat{r}_p(\omega; S)$. -/
theorem duhamelRadius_timeScale (S : StronglyContinuousSemigroup B) {c : ℝ} (hc : 0 < c)
    (ω : ℝ) {p : ℝ} (hp : 0 < p) :
    duhamelRadius (timeScale S c) (c * ω) p = c * duhamelRadius S ω p := by
  have hc0 : ENNReal.ofReal c⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne'
  rw [duhamelRadius_def, duhamelRadius_def, duhamelENorm_timeScale S hc ω hp,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le), inv_inv]

end DuhamelDefs

end Papers.arxiv_2303_09320

end
