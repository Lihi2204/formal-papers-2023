module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huajian Jiang, Xiaojun Cui, "Metric
   viscosity solutions and distance-like functions on the Wasserstein space", arXiv:2311.10618,
   https://arxiv.org/abs/2311.10618, DOI: https://doi.org/10.1016/j.difgeo.2026.102387. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10618.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.Topology.MetricSpace.Nonbranching
import PaperLib.Geometry.Metric.HopfRinow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Wasserstein Space Tools, Scaling Invariance of `(CS)`, and Non-Branching

Wasserstein preliminaries (`Theorem \ref{The2.6}`, `Lemma \ref{CON}`, `Theorem \ref{The2.7}`,
`Lemma \ref{Lem2.4}`, `Lemma \ref{Lem3.7}`), scaling invariance of `(CS)` (`Lemma \ref{Lem3.10}`),
and `[CV] Corollary 7.32` non-branching for `arXiv:2311.10618`.

Erratum (`Lemma \ref{Lem3.10}`, lines 796–797 of `main.tex`): the proof identifies
`(e_0, e_{L_n})_# α^n` and `(e_0, e_{L_n})_# β^n`, assuming optimal-coupling uniqueness;
`coupling_tail_scaling_invariant` proves scaling invariance for arbitrary couplings instead.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2311_10618

open Filter MeasureTheory Set Topology
open TauCeti (WassersteinSpace IsCoupling IsLengthSpace IsGeodesicSpace geodesicPaths
  IsDisplacementInterpolation IsOptimalCoupling IsCyclicallyMonotone transportCost wassersteinEDist)
open scoped ENNReal NNReal

/-! ### Dirac Embedding, Prokhorov, and Bounded Precompactness -/
section DiracAndProkhorov
variable {Y : Type*} [MeasurableSpace Y] [MetricSpace Y]

/-- The Dirac point-mass embedding `x ↦ δ_x` into `TauCeti.WassersteinSpace p Y`. -/
def diracWasserstein [OpensMeasurableSpace Y] (p : ℝ≥0∞) (x : Y) : WassersteinSpace p Y :=
  WassersteinSpace.mk (diracProba x) (TauCeti.hasFiniteMoment_dirac p x)

@[simp] theorem toProbabilityMeasure_diracWasserstein [OpensMeasurableSpace Y] (p : ℝ≥0∞) (x : Y) :
    ((diracWasserstein p x : WassersteinSpace p Y) : ProbabilityMeasure Y) = diracProba x :=
  WassersteinSpace.coe_mk _ _

theorem coe_diracWasserstein [OpensMeasurableSpace Y] (p : ℝ≥0∞) (x : Y) :
    (((diracWasserstein p x : WassersteinSpace p Y) : ProbabilityMeasure Y) : Measure Y) =
      Measure.dirac x := by rw [toProbabilityMeasure_diracWasserstein]; rfl

/-- The Dirac map `x ↦ δ_x` is an isometry `Y → P_p(Y)` for `1 ≤ p`. -/
theorem isometry_diracWasserstein [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] : Isometry (diracWasserstein p : Y → WassersteinSpace p Y) := by
  intro x y; rw [WassersteinSpace.edist_def, coe_diracWasserstein, coe_diracWasserstein]
  exact TauCeti.wassersteinEDist_dirac_dirac (zero_lt_one.trans_le Fact.out).ne' x y

/-- If `Y` is unbounded, then `P_p(Y)` is unbounded for `1 ≤ p`. -/
theorem wassersteinSpace_not_isBounded [CompleteSpace Y] [SecondCountableTopology Y]
    [BorelSpace Y] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y)) :
    ¬ Bornology.IsBounded (Set.univ : Set (WassersteinSpace p Y)) := fun hbdd ↦
  let ⟨C, hC⟩ := Metric.isBounded_iff.1 hbdd; hunb (Metric.isBounded_iff.2 ⟨C, fun x _ y _ ↦
    (isometry_diracWasserstein (p := p)).dist_eq x y ▸ hC (mem_univ _) (mem_univ _)⟩)

variable [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]

/-- Prokhorov's characterization of tight probability measure sets on a Polish space. -/
theorem prokhorov_iff_isCompact_closure {S : Set (ProbabilityMeasure Y)} :
    IsTightMeasureSet {((μ : ProbabilityMeasure Y) : Measure Y) | μ ∈ S} ↔ IsCompact (closure S) :=
  ⟨_root_.isCompact_closure_of_isTightMeasureSet, isTightMeasureSet_of_isCompact_closure⟩

/-- Every bounded sequence in `P_p(Y)` over locally compact Polish length `Y` has a weak limit. -/
theorem exists_subseq_weak_tendsto_of_isBounded [LocallyCompactSpace Y] [IsLengthSpace Y]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : ℕ → WassersteinSpace p Y}
    (hμ : Bornology.IsBounded (Set.range μ)) :
    ∃ (ν : WassersteinSpace p Y) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ (μ (φ k) : ProbabilityMeasure Y)) atTop (𝓝 (ν : ProbabilityMeasure Y)) :=
  have : ProperSpace Y := IsLengthSpace.properSpace_of_locallyCompactSpace
  WassersteinSpace.exists_strictMono_tendsto_of_isBounded_of_isTightMeasureSet hμ
    (WassersteinSpace.isTightMeasureSet_of_isBounded hμ)
end DiracAndProkhorov

/-! ### Private Tail & Triangle-Inequality Helpers -/
section
variable {Y : Type*} [PseudoMetricSpace Y]
private abbrev nndSet (y₀ : Y) (R : ℝ≥0) : Set Y := {y | R ≤ nndist y₀ y}
private abbrev nndPair (R : ℝ≥0) : Set (Y × Y) := {z | R ≤ nndist z.1 z.2}
private abbrev indY (y₀ : Y) (R : ℝ≥0) (q : ℝ) := (nndSet y₀ R).indicator fun y ↦ edist y₀ y ^ q
private abbrev indP (R : ℝ≥0) (q : ℝ) : Y × Y → ℝ≥0∞ :=
  (nndPair R).indicator fun z ↦ edist z.1 z.2 ^ q
private abbrev TailVanish [MeasurableSpace Y] (q : ℝ) (μ : ℕ → Measure Y) (y₀ : Y) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop, ∫⁻ y in nndSet y₀ R, edist y₀ y ^ q ∂(μ n) ≤ ε
private abbrev pm [MeasurableSpace Y] {p : ℝ≥0∞} (ν : WassersteinSpace p Y) : Measure Y :=
  ((ν : ProbabilityMeasure Y) : Measure Y)
end
private lemma two_rpow_ne_top {q : ℝ} (hq : 0 ≤ q) : (2 : ℝ≥0∞) ^ q ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofNat_ne_top
private theorem tail_le_of_add {u v h : ℕ → ℝ≥0 → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hu : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop, u n R ≤ ε)
    (hv : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop, v n R ≤ ε)
    (hle : ∀ R₁ R₂ : ℝ≥0, ∃ R : ℝ≥0, ∀ᶠ n in atTop, h n R ≤ c * u n R₁ + c * v n R₂) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop, h n R ≤ ε := fun ε hε ↦ by
  have hδ := lt_min (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' hc) one_pos
  obtain ⟨R₁, hR₁⟩ := hu _ hδ; obtain ⟨R₂, hR₂⟩ := hv _ hδ; obtain ⟨R, hR⟩ := hle R₁ R₂
  have h1 := (mul_le_mul_right (min_le_left (ε / 2 / c) 1) c).trans ENNReal.mul_div_le
  exact ⟨R, (hR.and (hR₁.and hR₂)).mono fun n ⟨hn, hn₁, hn₂⟩ ↦ hn.trans ((add_le_add
    (mul_le_mul_right hn₁ c) (mul_le_mul_right hn₂ c)).trans ((add_le_add h1 h1).trans_eq
    (ENNReal.add_halves ε)))⟩
private theorem scaled_tail_iff_tendsto_limsup_real {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (ν : ℕ → WassersteinSpace p Y) (y₀ : Y) {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, 0 ≤ b n) : (∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ≥0, ∀ᶠ n in atTop, ENNReal.ofReal (a n) *
      ∫⁻ y in nndSet y₀ ((b n).toNNReal * r), edist y₀ y ^ p.toReal ∂(pm (ν n)) ≤ ε) ↔
    (∃ R₀ : ℝ, IsBoundedUnder (· ≤ ·) atTop fun n ↦ a n * ∫ y in {y : Y | b n * R₀ ≤ dist y₀ y},
      dist y₀ y ^ p.toReal ∂(pm (ν n))) ∧ Tendsto (fun R : ℝ ↦ limsup (fun n ↦ a n *
      ∫ y in {y : Y | b n * R ≤ dist y₀ y}, dist y₀ y ^ p.toReal ∂(pm (ν n))) atTop)
      atTop (𝓝 0) := by
  let G R n := a n * ∫ y in {y : Y | b n * R ≤ dist y₀ y}, dist y₀ y ^ p.toReal ∂(pm (ν n))
  let H (r : ℝ≥0) n := ENNReal.ofReal (a n) *
    ∫⁻ y in nndSet y₀ ((b n).toNNReal * r), edist y₀ y ^ p.toReal ∂(pm (ν n))
  have hG_nn R n : 0 ≤ G R n :=
    mul_nonneg (ha n) (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg _)
  have hG_anti {R₁ R₂ n} (hR : R₁ ≤ R₂) : G R₂ n ≤ G R₁ n := mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (by simpa only [dist_comm] using
      (WassersteinSpace.integrable_dist_rpow (ν n) y₀).integrableOn) (ae_of_all _ fun _ ↦
      Real.rpow_nonneg dist_nonneg _) (LE.le.eventuallySubset fun _ hy ↦
      (mul_le_mul_of_nonneg_left hR (hb n)).trans hy)) (ha n)
  have hGH (R : ℝ) n : G R n = (H R.toNNReal n).toReal := by
    dsimp [G, H]
    have hs : {y : Y | b n * R ≤ dist y₀ y} = nndSet y₀ ((b n).toNNReal * R.toNNReal) :=
      Set.ext fun y ↦ by
        change b n * R ≤ dist y₀ y ↔ (b n).toNNReal * R.toNNReal ≤ nndist y₀ y
        rw [← Real.toNNReal_mul (hb n), Real.toNNReal_le_iff_le_coe, coe_nndist]
    rw [hs, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.rpow_nonneg dist_nonneg _)
        (by simpa only [dist_comm] using
          (WassersteinSpace.integrable_dist_rpow (ν n) y₀).integrableOn.aestronglyMeasurable),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha n)]
    exact congrArg (a n * ENNReal.toReal ·) (lintegral_congr fun _ ↦ by
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg ENNReal.toReal_nonneg])
  refine ⟨fun htail ↦ ?_, fun ⟨⟨R₀, C, hC⟩, hlim⟩ ε hε ↦ ?_⟩
  · have hle (r : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ᶠ n in atTop, H r n ≤ ENNReal.ofReal δ) :
        ∀ᶠ n in atTop, G r n ≤ δ := h.mono fun n hn ↦ by
      simpa only [hGH r n, Real.toNNReal_coe] using ENNReal.toReal_le_of_le_ofReal hδ hn
    let ⟨r₁, hr₁⟩ := htail 1 one_pos
    refine ⟨⟨r₁, 1, eventually_map.2 (hle r₁ zero_le_one (by simpa using hr₁))⟩,
      Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨r₂, hr₂⟩ := htail (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε))
    refine ⟨r₂, fun R hR ↦ ?_⟩
    have hb' := (hle r₂ (half_pos hε).le hr₂).mono fun n hn ↦ (hG_anti hR).trans hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_limsup_of_frequently_le (.of_forall (hG_nn R))
      ⟨ε / 2, hb'⟩)]
    exact (limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.2
      (.of_forall (hG_nn R))⟩) hb').trans_lt (half_lt_self hε)
  · have htop : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)
    have hδ : 0 < (min ε 1).toReal := ENNReal.toReal_pos (lt_min hε one_pos).ne' htop
    obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.1 hlim) ((min ε 1).toReal / 2) (half_pos hδ)
    refine ⟨(max R₀ R₁).toNNReal, (eventually_lt_of_limsup_lt ((le_abs_self _).trans_lt (by
        simpa only [Real.dist_eq, sub_zero] using hR₁ (max R₀ R₁) (le_max_right R₀ R₁)))
      ⟨C, eventually_map.2 ((eventually_map.1 hC).mono fun n hn ↦ (hG_anti
        (le_max_left R₀ R₁)).trans hn)⟩).mono fun n hn ↦ (ENNReal.ofReal_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top
        ((TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (zero_lt_one.trans_le
          Fact.out).ne' hp y₀ _).1 (ν n).hasFiniteMoment) (setLIntegral_le_lintegral _ _))) ▸
      ENNReal.ofReal_le_ofReal ((hGH _ n ▸ hn.le).trans (half_le_self hδ.le))).trans
      ((ENNReal.ofReal_toReal htop).le.trans (min_le_left ε 1))⟩
private theorem const_measure_tail {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ω₀ : WassersteinSpace p Y) (y₀ : Y) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ R₀ : ℝ≥0, ∫⁻ x in nndSet y₀ R₀, edist y₀ x ^ p.toReal ∂(pm ω₀) ≤ δ :=
  let ⟨R₀, hR₀⟩ := WassersteinSpace.exists_setLIntegral_edist_rpow_le
    (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := ω₀)) y₀ hδ; ⟨R₀, hR₀.exists.choose_spec⟩
private theorem tail_ind_triangle {Y : Type*} [PseudoMetricSpace Y] {q : ℝ} (hq : 0 ≤ q)
    {a b c : Y} {r₁ r₂ r : ℝ≥0} (hr : max (2 * r₁) (2 * r₂) ≤ r) :
    indP r q (a, b) ≤ (2 : ℝ≥0∞) ^ q * indP r₁ q (a, c) + (2 : ℝ≥0∞) ^ q * indP r₂ q (c, b) := by
  by_cases hab : r ≤ nndist a b; swap; · simp [indP, hab]
  have hb {u v : Y} {rk : ℝ≥0} (hk : 2 * rk ≤ max (2 * r₁) (2 * r₂))
      (hd : nndist a b ≤ 2 * nndist u v) : edist a b ^ q ≤ (2 : ℝ≥0∞) ^ q * indP rk q (u, v) := by
    rw [indP, indicator_of_mem ((mul_le_mul_iff_right₀ two_pos).1 ((hk.trans hr).trans
        (hab.trans hd)) : (u, v) ∈ nndPair rk), ← ENNReal.mul_rpow_of_nonneg _ _ hq,
      edist_nndist, edist_nndist, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul]
    exact ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 hd) hq
  rw [indP, indicator_of_mem (hab : (a, b) ∈ nndPair r)]
  refine (le_total (nndist a c) (nndist c b)).elim (fun _ ↦ le_add_of_nonneg_of_le zero_le
    (hb (le_max_right _ _) ?_)) fun _ ↦ le_add_of_le_of_nonneg (hb (le_max_left _ _) ?_) zero_le
  all_goals exact (nndist_triangle a c b).trans (by rw [two_mul]; gcongr)
private lemma lintegral_le_add_mul {α : Type*} [MeasurableSpace α] (μ : Measure α) {c : ℝ≥0∞}
    (hc : c ≠ ∞) {f g h : α → ℝ≥0∞} (hg : Measurable g) (hle : ∀ x, f x ≤ c * g x + c * h x) :
    ∫⁻ x, f x ∂μ ≤ c * ∫⁻ x, g x ∂μ + c * ∫⁻ x, h x ∂μ := (lintegral_mono hle).trans_eq <| by
  rw [lintegral_add_left (hg.const_mul _), lintegral_const_mul' _ _ hc, lintegral_const_mul' _ _ hc]
section CouplingInequalities
variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
private lemma mSetY (y₀ : Y) (R : ℝ≥0) : MeasurableSet (nndSet y₀ R) :=
  measurableSet_le measurable_const (continuous_const.nndist continuous_id).measurable
private lemma mIndY (y₀ : Y) (R : ℝ≥0) (q : ℝ) : Measurable (indY y₀ R q) :=
  ((continuous_const.edist continuous_id).measurable.pow_const q).indicator (mSetY y₀ R)
variable [SecondCountableTopology Y]
private lemma mSetP (R : ℝ≥0) : MeasurableSet (nndPair (Y := Y) R) :=
  measurableSet_le measurable_const (continuous_fst.nndist continuous_snd).measurable
private lemma mIndP (R : ℝ≥0) (q : ℝ) : Measurable (indP (Y := Y) R q) :=
  ((continuous_fst.edist continuous_snd).measurable.pow_const q).indicator (mSetP R)
private theorem setLIntegral_marginal_tail_le_coupling_add (q : ℝ) (hq : 0 ≤ q)
    {π : Measure (Y × Y)} {μ₁ μ₂ : Measure Y} (hπ : IsCoupling π μ₁ μ₂) (y₀ : Y) (R₁ R₂ : ℝ≥0) :
    ∫⁻ x in nndSet y₀ (max (2 * R₁) (2 * R₂)), edist y₀ x ^ q ∂μ₁ ≤
      (2 : ℝ≥0∞) ^ q * ∫⁻ z in nndPair R₁, edist z.1 z.2 ^ q ∂π +
      (2 : ℝ≥0∞) ^ q * ∫⁻ y in nndSet y₀ R₂, edist y₀ y ^ q ∂μ₂ := by
  rw [← lintegral_indicator (mSetY y₀ _), ← hπ.lintegral_comp_fst (mIndY y₀ _ q).aemeasurable]
  refine (lintegral_le_add_mul π (two_rpow_ne_top hq) (mIndP R₁ q) (h := fun z ↦ indY y₀ R₂ q z.2)
    fun z ↦ ?_).trans_eq (by rw [lintegral_indicator (mSetP R₁),
    hπ.lintegral_comp_snd (mIndY y₀ R₂ q).aemeasurable, lintegral_indicator (mSetY y₀ R₂)])
  simpa only [indY, indP, indicator_apply, mem_ofPred_eq, nndist_comm _ y₀, edist_comm _ y₀] using
    tail_ind_triangle hq (a := z.1) (b := y₀) (c := z.2) (r₁ := R₁) (r₂ := R₂) le_rfl
private theorem setLIntegral_coupling_tail_le_marginal_add (q : ℝ) (hq : 0 ≤ q)
    {π : Measure (Y × Y)} {μ₁ μ₂ : Measure Y} (hπ : IsCoupling π μ₁ μ₂) (y₀ : Y) (R₁ R₂ : ℝ≥0) :
    ∫⁻ z in nndPair (max (2 * R₁) (2 * R₂)), edist z.1 z.2 ^ q ∂π ≤
      (2 : ℝ≥0∞) ^ q * ∫⁻ x in nndSet y₀ R₁, edist y₀ x ^ q ∂μ₁ +
      (2 : ℝ≥0∞) ^ q * ∫⁻ y in nndSet y₀ R₂, edist y₀ y ^ q ∂μ₂ := by
  rw [← lintegral_indicator (mSetP (Y := Y) _)]
  refine (lintegral_le_add_mul π (two_rpow_ne_top hq)
    (show Measurable fun z : Y × Y ↦ indY y₀ R₁ q z.1 from (mIndY y₀ R₁ q).comp measurable_fst)
    (h := fun z ↦ indY y₀ R₂ q z.2) fun z ↦ ?_).trans_eq (by rw [hπ.lintegral_comp_fst
      (mIndY y₀ R₁ q).aemeasurable, hπ.lintegral_comp_snd (mIndY y₀ R₂ q).aemeasurable,
      lintegral_indicator (mSetY y₀ R₁), lintegral_indicator (mSetY y₀ R₂)])
  simpa only [indY, indP, indicator_apply, mem_ofPred_eq, nndist_comm _ y₀, edist_comm _ y₀] using
    tail_ind_triangle hq (a := z.1) (b := z.2) (c := y₀) (r₁ := R₁) (r₂ := R₂) le_rfl
private theorem lintegral_swap_tail (π : Measure (Y × Y)) (q : ℝ) (R : ℝ≥0) :
    ∫⁻ z in nndPair R, edist z.1 z.2 ^ q ∂(π.map Prod.swap) =
      ∫⁻ z in nndPair R, edist z.1 z.2 ^ q ∂π := by
  rw [← lintegral_indicator (mSetP R), lintegral_map (mIndP R q) measurable_swap,
    ← lintegral_indicator (mSetP R)]
  exact lintegral_congr fun z ↦ by simp only [indP, indicator_apply, mem_ofPred_eq,
    Prod.fst_swap, Prod.snd_swap, nndist_comm, edist_comm]
private theorem scaled_marginal_tail_iff_coupling_tail (q : ℝ) (hq : 0 ≤ q) (y₀ : Y)
    (w : ℕ → ℝ≥0∞) (L : ℕ → ℝ≥0) {μ₁ μ₂ : ℕ → Measure Y} {π : ℕ → Measure (Y × Y)}
    (hπ : ∀ n, IsCoupling (π n) (μ₁ n) (μ₂ n)) (h₂ : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop,
      w n * ∫⁻ y in nndSet y₀ (L n * R), edist y₀ y ^ q ∂(μ₂ n) ≤ ε) :
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop,
      w n * ∫⁻ y in nndSet y₀ (L n * R), edist y₀ y ^ q ∂(μ₁ n) ≤ ε) ↔
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop,
      w n * ∫⁻ z in nndPair (L n * R), edist z.1 z.2 ^ q ∂(π n) ≤ ε) := by
  have hstep {a b d : ℝ≥0∞} (n) (h : a ≤ (2 : ℝ≥0∞) ^ q * b + (2 : ℝ≥0∞) ^ q * d) :
      w n * a ≤ (2 : ℝ≥0∞) ^ q * (w n * b) + (2 : ℝ≥0∞) ^ q * (w n * d) :=
    (mul_le_mul_right h (w n)).trans_eq (by rw [mul_add, mul_left_comm (w n), mul_left_comm (w n)])
  have hmax (n R₁ R₂) : L n * (2 * max R₁ R₂) = max (2 * (L n * R₁)) (2 * (L n * R₂)) := by
    rw [← mul_max_of_nonneg _ _ zero_le, ← mul_max_of_nonneg _ _ zero_le, mul_left_comm]
  refine ⟨fun h₁ ↦ tail_le_of_add (two_rpow_ne_top hq) h₁ h₂ fun R₁ R₂ ↦ ⟨2 * max R₁ R₂,
    .of_forall fun n ↦ hstep n (hmax n R₁ R₂ ▸ setLIntegral_coupling_tail_le_marginal_add q hq
      (hπ n) y₀ _ _)⟩, fun hπ_t ↦ tail_le_of_add (two_rpow_ne_top hq) hπ_t h₂ fun R₁ R₂ ↦ ⟨2 *
    max R₁ R₂, .of_forall fun n ↦ hstep n (hmax n R₁ R₂ ▸
      setLIntegral_marginal_tail_le_coupling_add q hq (hπ n) y₀ _ _)⟩⟩
private theorem marginal_tail_iff_coupling_tail_of_tail (q : ℝ) (hq : 0 ≤ q) (y₀ : Y)
    {μ₁ μ₂ : ℕ → Measure Y} {π : ℕ → Measure (Y × Y)}
    (hπ : ∀ n, IsCoupling (π n) (μ₁ n) (μ₂ n)) (h₂ : TailVanish q μ₂ y₀) :
    TailVanish q μ₁ y₀ ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop,
      ∫⁻ z in nndPair R, edist z.1 z.2 ^ q ∂(π n) ≤ ε := by
  simpa only [one_mul] using scaled_marginal_tail_iff_coupling_tail q hq y₀ (fun _ ↦ 1)
    (fun _ ↦ 1) hπ (by simpa only [one_mul] using h₂)
end CouplingInequalities

/-! ### Convergence, Geodesics, and Coupling Tails in `P_p(Y)` -/
section WassersteinAndCouplings
open scoped unitInterval
variable {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Fixed-basepoint `W_p`-convergence via weak convergence and uniform `p`-moment tails. -/
theorem tendsto_wasserstein_iff_weak_and_tail_at {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {μs : ℕ → WassersteinSpace p Y} {μ : WassersteinSpace p Y} (y₀ : Y) : Tendsto μs atTop (𝓝 μ) ↔
      Tendsto (fun n ↦ (μs n : ProbabilityMeasure Y)) atTop (𝓝 (μ : ProbabilityMeasure Y)) ∧
        ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop, ∫⁻ y in {y | R ≤ nndist y₀ y},
          edist y₀ y ^ p.toReal ∂((μs n : ProbabilityMeasure Y) : Measure Y) ≤ ε :=
  ⟨fun h ↦ ⟨(WassersteinSpace.continuous_toProbabilityMeasure.tendsto μ).comp h, fun _ hε ↦
      WassersteinSpace.exists_setLIntegral_edist_rpow_le h y₀ hε⟩, fun ⟨hw, htail⟩ ↦
    (WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral hp y₀).2 ⟨hw,
      TauCeti.tendsto_lintegral_edist_rpow (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne'
        hp) hw y₀ fun ε hε ↦ let ⟨R, hR⟩ := htail ε hε; ⟨R, hR.mono fun _ hn ↦
          (lintegral_mono_set fun _ hy ↦ le_of_lt (α := ℝ≥0) hy).trans hn⟩⟩⟩

/-- Characterization of `W_p`-convergence via weak convergence and uniform `p`-moment tails. -/
theorem tendsto_wasserstein_iff_weak_and_tail {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {μs : ℕ → WassersteinSpace p Y} {μ : WassersteinSpace p Y} : Tendsto μs atTop (𝓝 μ) ↔
      Tendsto (fun n ↦ (μs n : ProbabilityMeasure Y)) atTop (𝓝 (μ : ProbabilityMeasure Y)) ∧
        ∀ y₀ : Y, ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop, ∫⁻ y in {y | R ≤ nndist y₀ y},
          edist y₀ y ^ p.toReal ∂((μs n : ProbabilityMeasure Y) : Measure Y) ≤ ε :=
  ⟨fun h ↦ ⟨(WassersteinSpace.continuous_toProbabilityMeasure.tendsto μ).comp h, fun y₀ ↦
      ((tendsto_wasserstein_iff_weak_and_tail_at hp y₀).1 h).2⟩, fun ⟨hw, htail⟩ ↦
    let ⟨y₀⟩ : Nonempty Y := Measure.nonempty_of_neZero (pm μ)
    (tendsto_wasserstein_iff_weak_and_tail_at hp y₀).2 ⟨hw, htail y₀⟩⟩

/-- Existential-basepoint characterization of `W_p`-convergence via weak convergence and tails. -/
theorem tendsto_wasserstein_iff_weak_and_exists_tail {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {μs : ℕ → WassersteinSpace p Y} {μ : WassersteinSpace p Y} : Tendsto μs atTop (𝓝 μ) ↔ ∃ y₀ : Y,
      Tendsto (fun n ↦ (μs n : ProbabilityMeasure Y)) atTop (𝓝 (μ : ProbabilityMeasure Y)) ∧
        ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop, ∫⁻ y in {y | R ≤ nndist y₀ y},
          edist y₀ y ^ p.toReal ∂((μs n : ProbabilityMeasure Y) : Measure Y) ≤ ε :=
  ⟨fun h ↦ let ⟨y₀⟩ : Nonempty Y := Measure.nonempty_of_neZero (pm μ)
      ⟨y₀, (tendsto_wasserstein_iff_weak_and_tail_at hp y₀).1 h⟩,
    fun ⟨y₀, h⟩ ↦ (tendsto_wasserstein_iff_weak_and_tail_at hp y₀).2 h⟩

/-- Real `lim_{R→∞} limsup ∫_{d(y₀, y) ≥ R} d(y₀, y)^p dμ_n = 0` criterion for `W_p`-convergence. -/
theorem tendsto_wasserstein_iff_weak_and_limsup_tail {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {μs : ℕ → WassersteinSpace p Y} {μ : WassersteinSpace p Y} (y₀ : Y) : Tendsto μs atTop (𝓝 μ) ↔
      Tendsto (fun n ↦ (μs n : ProbabilityMeasure Y)) atTop (𝓝 (μ : ProbabilityMeasure Y)) ∧
        (∃ R₀ : ℝ, Filter.IsBoundedUnder (· ≤ ·) atTop fun n ↦ ∫ y in {y : Y | R₀ ≤ dist y₀ y},
          dist y₀ y ^ p.toReal ∂((μs n : ProbabilityMeasure Y) : Measure Y)) ∧
        Tendsto (fun R : ℝ ↦ Filter.limsup (fun n ↦ ∫ y in {y : Y | R ≤ dist y₀ y},
          dist y₀ y ^ p.toReal ∂((μs n : ProbabilityMeasure Y) : Measure Y)) atTop) atTop (𝓝 0) :=
  (tendsto_wasserstein_iff_weak_and_tail_at hp y₀).trans (and_congr_right fun _ ↦ by
    simpa only [one_mul, Real.toNNReal_one, ENNReal.ofReal_one] using
      scaled_tail_iff_tendsto_limsup_real hp μs y₀ (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one))

/-- Characterization of unit-speed geodesics in `P_p(Y)` via optimal dynamic plans. -/
theorem isUnitSpeedGeodesic_wassersteinSpace_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) {γ : ℝ → WassersteinSpace p Y} {μ ν : WassersteinSpace p Y} :
    IsUnitSpeedGeodesic γ μ ν ↔ γ 0 = μ ∧ γ (dist μ ν) = ν ∧ IsDisplacementInterpolation p
      (fun t : I ↦ (γ ((t : ℝ) * dist μ ν) : ProbabilityMeasure Y)) := by
  have hI := WassersteinSpace.isGeodesicSegment_iff_isDisplacementInterpolation (X := Y) hp1 hp
    (γ := fun t ↦ γ (t * dist μ ν))
  refine ⟨fun h ↦ ⟨h.1, h.2.1, hI.1
      (by simpa only [zero_mul, one_mul, h.1, h.2.1] using h.isGeodesicSegment)⟩,
    fun ⟨h0, hL, hdisp⟩ ↦ (eq_or_ne (dist μ ν) 0).elim (fun hd ↦ ⟨h0, hL, fun s hs t ht ↦ by
      simp [le_antisymm (hd ▸ hs.2) hs.1, le_antisymm (hd ▸ ht.2) ht.1]⟩) fun hd ↦ (funext fun t ↦
        congrArg γ (div_mul_cancel₀ t hd) : (fun t ↦ γ (t / dist μ ν * dist μ ν)) = γ) ▸
      isUnitSpeedGeodesic_of_isGeodesicSegment
        (by simpa only [zero_mul, one_mul, h0, hL] using hI.2 hdisp)⟩

/-- Existence of unit-speed geodesics in `P_p(Y)` over locally compact Polish length spaces. -/
theorem exists_isUnitSpeedGeodesic_wassersteinSpace [LocallyCompactSpace Y] [IsLengthSpace Y]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ ν : WassersteinSpace p Y) :
    ∃ γ : ℝ → WassersteinSpace p Y, IsUnitSpeedGeodesic γ μ ν :=
  have : IsGeodesicSpace Y := IsLengthSpace.hopf_rinow.2
  let ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment μ ν
  ⟨fun t ↦ γ (t / dist μ ν), isUnitSpeedGeodesic_of_isGeodesicSegment hγ⟩

/-- Coupling-tail characterization of `W_p`-convergence (existential coupling form). -/
theorem tendsto_wasserstein_iff_weak_and_exists_coupling_tail {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {μs : ℕ → WassersteinSpace p Y} {μ : WassersteinSpace p Y} :
    Tendsto μs atTop (𝓝 μ) ↔
      ∃ (νs : ℕ → WassersteinSpace p Y) (ν : WassersteinSpace p Y) (π : ℕ → Measure (Y × Y)),
        Tendsto νs atTop (𝓝 ν) ∧ Tendsto (fun n ↦ (μs n : ProbabilityMeasure Y)) atTop
          (𝓝 (μ : ProbabilityMeasure Y)) ∧ (∀ n, IsCoupling (π n)
          ((μs n : ProbabilityMeasure Y) : Measure Y) ((νs n : ProbabilityMeasure Y) : Measure Y)) ∧
        ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop,
          ∫⁻ z in {z : Y × Y | R ≤ nndist z.1 z.2}, edist z.1 z.2 ^ p.toReal ∂(π n) ≤ ε :=
  let ⟨y₀⟩ : Nonempty Y := Measure.nonempty_of_neZero (pm μ)
  ⟨fun h ↦ let hm := ((tendsto_wasserstein_iff_weak_and_tail_at hp y₀).1 h).2
      ⟨μs, μ, fun n ↦ (pm (μs n)).prod (pm (μs n)), h,
        (WassersteinSpace.continuous_toProbabilityMeasure.tendsto μ).comp h, fun _ ↦
        TauCeti.isCoupling_prod _ _, (marginal_tail_iff_coupling_tail_of_tail p.toReal
          ENNReal.toReal_nonneg y₀ (fun _ ↦ TauCeti.isCoupling_prod _ _) hm).1 hm⟩,
    fun ⟨_, _, _, hν, hw, hπ, htail⟩ ↦ (tendsto_wasserstein_iff_weak_and_tail_at hp y₀).2 ⟨hw,
      (marginal_tail_iff_coupling_tail_of_tail p.toReal ENNReal.toReal_nonneg y₀ hπ
        ((tendsto_wasserstein_iff_weak_and_tail_at hp y₀).1 hν).2).2 htail⟩⟩

/-- Coupling-tail characterization of `W_p`-convergence (universal over couplings). -/
theorem tendsto_wasserstein_iff_weak_and_coupling_tail {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {μs : ℕ → WassersteinSpace p Y} {μ : WassersteinSpace p Y} : Tendsto μs atTop (𝓝 μ) ↔
      ∃ (νs : ℕ → WassersteinSpace p Y) (ν : WassersteinSpace p Y), Tendsto νs atTop (𝓝 ν) ∧
        Tendsto (fun n ↦ (μs n : ProbabilityMeasure Y)) atTop (𝓝 (μ : ProbabilityMeasure Y)) ∧
        ∀ π : ℕ → Measure (Y × Y), (∀ n, IsCoupling (π n)
          ((μs n : ProbabilityMeasure Y) : Measure Y) ((νs n : ProbabilityMeasure Y) : Measure Y)) →
          ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop,
            ∫⁻ z in {z : Y × Y | R ≤ nndist z.1 z.2}, edist z.1 z.2 ^ p.toReal ∂(π n) ≤ ε :=
  let ⟨y₀⟩ : Nonempty Y := Measure.nonempty_of_neZero (pm μ)
  ⟨fun h ↦ ⟨μs, μ, h, (WassersteinSpace.continuous_toProbabilityMeasure.tendsto μ).comp h,
      fun _ hπ ↦ let hm := ((tendsto_wasserstein_iff_weak_and_tail_at hp y₀).1 h).2
      (marginal_tail_iff_coupling_tail_of_tail p.toReal ENNReal.toReal_nonneg y₀ hπ hm).1 hm⟩,
    fun ⟨νs, ν, hν, hw, hall⟩ ↦ (tendsto_wasserstein_iff_weak_and_exists_coupling_tail hp).2
      ⟨νs, ν, _, hν, hw, fun _ ↦ TauCeti.isCoupling_prod _ _,
        hall _ fun _ ↦ TauCeti.isCoupling_prod _ _⟩⟩
end WassersteinAndCouplings

/-! ### Scaling Invariance and `(CS)` Invariance on `P_p(X)` -/
section CSInvariance
variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
private abbrev NormTailVanish {p : ℝ≥0∞} [Fact (1 ≤ p)] (ω₀ : WassersteinSpace p X)
    (ω : ℕ → WassersteinSpace p X) (μ : ℕ → Measure X) (y₀ : X) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop, ENNReal.ofReal (dist ω₀ (ω n))⁻¹ ^ p.toReal *
    ∫⁻ y in {y : X | (dist ω₀ (ω n)).toNNReal * R ≤ nndist y₀ y}, edist y₀ y ^ p.toReal ∂(μ n) ≤ ε
private theorem tendsto_dist_atTop_change {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : ℕ → WassersteinSpace p X}
    (ω₀ ω₀' : WassersteinSpace p X) (hdiv : Tendsto (fun n ↦ dist ω₀ (ω n)) atTop atTop) :
    Tendsto (fun n ↦ dist ω₀' (ω n)) atTop atTop := tendsto_atTop_atTop.2 fun b ↦
  let ⟨N, hN⟩ := tendsto_atTop_atTop.1 hdiv (b + dist ω₀ ω₀')
  ⟨N, fun n hn ↦ by linarith [hN n hn, dist_triangle ω₀ ω₀' (ω n)]⟩

/-- Normalized coupling-tail scaling invariance when `L_n = dist ω₀ (ω n) → ∞`. -/
theorem coupling_tail_scaling_invariant {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ω₀ : WassersteinSpace p X) (ω : ℕ → WassersteinSpace p X)
    (hdiv : Tendsto (fun n ↦ dist ω₀ (ω n)) atTop atTop) (π : ℕ → Measure (X × X))
    (hπ : ∀ n, IsCoupling (π n) ((ω₀ : ProbabilityMeasure X) : Measure X)
      ((ω n : ProbabilityMeasure X) : Measure X)) (y₀ : X) :
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop, ENNReal.ofReal (dist ω₀ (ω n))⁻¹ ^ p.toReal *
      ∫⁻ z in {z : X × X | (dist ω₀ (ω n)).toNNReal * R ≤ nndist z.1 z.2},
        edist z.1 z.2 ^ p.toReal ∂(π n) ≤ ε) ↔
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop, ENNReal.ofReal (dist ω₀ (ω n))⁻¹ ^ p.toReal *
      ∫⁻ y in {y : X | (dist ω₀ (ω n)).toNNReal * R ≤ nndist y₀ y},
        edist y₀ y ^ p.toReal ∂((ω n : ProbabilityMeasure X) : Measure X) ≤ ε) := by
  let L n := (dist ω₀ (ω n)).toNNReal; let w n := ENNReal.ofReal (dist ω₀ (ω n))⁻¹ ^ p.toReal
  simpa only [lintegral_swap_tail] using (scaled_marginal_tail_iff_coupling_tail p.toReal
    ENNReal.toReal_nonneg y₀ w L (fun n ↦ (hπ n).swap) fun ε hε ↦
      let ⟨R₀, hR₀⟩ := const_measure_tail ω₀ y₀ hε
      ⟨1, (hdiv.eventually_ge_atTop (max 1 R₀)).mono fun n hn ↦
        (mul_le_mul' ((ENNReal.rpow_le_rpow (ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀
          ((le_max_left 1 _).trans hn))) ENNReal.toReal_nonneg).trans_eq (ENNReal.one_rpow _))
          ((lintegral_mono_set fun _ hx ↦ ((NNReal.coe_le_coe.1 (le_max_of_le_left
            ((le_max_right 1 _).trans hn) : (R₀ : ℝ) ≤ L n)).trans_eq (mul_one _).symm).trans
            hx).trans hR₀)).trans_eq (one_mul ε)⟩).symm

/-- Real `lim_{R→∞} limsup L_n⁻¹^p ∫_{d(y₀, y) ≥ L_n R} d(y₀, y)^p dω_n = 0` scaling invariance. -/
theorem coupling_tail_scaling_invariant_limsup {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (ω₀ : WassersteinSpace p X) (ω : ℕ → WassersteinSpace p X)
    (hdiv : Tendsto (fun n ↦ dist ω₀ (ω n)) atTop atTop) (π : ℕ → Measure (X × X))
    (hπ : ∀ n, IsCoupling (π n) ((ω₀ : ProbabilityMeasure X) : Measure X)
      ((ω n : ProbabilityMeasure X) : Measure X)) (y₀ : X) :
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ n in atTop, ENNReal.ofReal (dist ω₀ (ω n))⁻¹ ^ p.toReal *
      ∫⁻ z in {z : X × X | (dist ω₀ (ω n)).toNNReal * R ≤ nndist z.1 z.2},
        edist z.1 z.2 ^ p.toReal ∂(π n) ≤ ε) ↔
    (∃ R₀ : ℝ, Filter.IsBoundedUnder (· ≤ ·) atTop fun n ↦ (dist ω₀ (ω n))⁻¹ ^ p.toReal *
      ∫ y in {y : X | dist ω₀ (ω n) * R₀ ≤ dist y₀ y},
        dist y₀ y ^ p.toReal ∂((ω n : ProbabilityMeasure X) : Measure X)) ∧
    Tendsto (fun R : ℝ ↦ Filter.limsup (fun n ↦ (dist ω₀ (ω n))⁻¹ ^ p.toReal *
      ∫ y in {y : X | dist ω₀ (ω n) * R ≤ dist y₀ y},
        dist y₀ y ^ p.toReal ∂((ω n : ProbabilityMeasure X) : Measure X)) atTop) atTop (𝓝 0) := by
  rw [coupling_tail_scaling_invariant ω₀ ω hdiv π hπ y₀]
  simpa only [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 dist_nonneg) ENNReal.toReal_nonneg]
    using scaled_tail_iff_tendsto_limsup_real hp ω y₀
      (fun _ ↦ Real.rpow_nonneg (inv_nonneg.2 dist_nonneg) _) (fun _ ↦ dist_nonneg)

private theorem normalized_moment_tail_basepoint_change {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ω₀ ω₀' : WassersteinSpace p X) (ω : ℕ → WassersteinSpace p X)
    (hdiv : Tendsto (fun n ↦ dist ω₀ (ω n)) atTop atTop) (y₀ : X) :
    NormTailVanish ω₀ ω (fun n ↦ pm (ω n)) y₀ →
      NormTailVanish ω₀' ω (fun n ↦ pm (ω n)) y₀ := fun h ε hε ↦ by
  obtain ⟨R, hR⟩ := h (ε / (2 : ℝ≥0∞) ^ p.toReal)
    (ENNReal.div_pos hε.ne' (two_rpow_ne_top ENNReal.toReal_nonneg))
  refine ⟨2 * R, (hR.and ((hdiv.eventually_ge_atTop (2 * dist ω₀ ω₀')).and
    (hdiv.eventually_gt_atTop 0))).mono fun n ⟨hn, hn2, hn0⟩ ↦ ?_⟩
  have htri := dist_triangle ω₀ ω₀' (ω n)
  have hinv : (dist ω₀' (ω n))⁻¹ ≤ 2 * (dist ω₀ (ω n))⁻¹ := by
    rw [inv_le_comm₀ (by linarith) (by positivity), mul_inv_rev, inv_inv]; linarith
  refine ((mul_le_mul' ((ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hinv)
    ENNReal.toReal_nonneg).trans_eq (by rw [ENNReal.ofReal_mul (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ENNReal.ofReal_ofNat]))
    (lintegral_mono_set fun _ hy ↦ (NNReal.coe_le_coe.1 (by
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ dist_nonneg]
      nlinarith [NNReal.coe_nonneg R])).trans hy)).trans_eq (mul_assoc _ _ _)).trans
    ((mul_le_mul_right hn _).trans ENNReal.mul_div_le)
private theorem geodesic_slice_coupling_scaling {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp : p ≠ ∞) {r : ℝ} (hr : 0 < r) {ω₀ ωn : WassersteinSpace p X}
    {γ : ℝ → WassersteinSpace p X} (hγ : IsUnitSpeedGeodesic γ ω₀ ωn) :
    ∃ (ξ π : Measure (X × X)), IsCoupling ξ (pm ω₀) (pm (γ r)) ∧ IsCoupling π (pm ω₀) (pm ωn) ∧
      (r ≤ dist ω₀ ωn → ∀ R : ℝ≥0, ∫⁻ z in nndPair R, edist z.1 z.2 ^ p.toReal ∂ξ =
        ENNReal.ofReal r ^ p.toReal * (ENNReal.ofReal (dist ω₀ ωn)⁻¹ ^ p.toReal *
          ∫⁻ z in nndPair ((dist ω₀ ωn).toNNReal * (R / r.toNNReal)),
            edist z.1 z.2 ^ p.toReal ∂π)) := by
  by_cases hn : r ≤ dist ω₀ ωn; swap
  · exact ⟨_, _, TauCeti.isCoupling_prod _ _, TauCeti.isCoupling_prod _ _, fun h ↦ absurd h hn⟩
  set L := dist ω₀ ωn; have hL : 0 < L := hr.trans_le hn; have hq := ENNReal.toReal_nonneg (a := p)
  obtain ⟨α, _, hαgeo, hαmarg, -⟩ := TauCeti.isDisplacementInterpolation_iff.1
    ((isUnitSpeedGeodesic_wassersteinSpace_iff hp1 hp).1 hγ).2.2
  let t₀ : unitInterval := ⟨r / L, div_nonneg hr.le hL.le, (div_le_one hL).2 hn⟩
  refine ⟨α.map fun c ↦ (c 0, c t₀), α.map fun c ↦ (c 0, c 1), ?_, ?_, fun _ R ↦ ?_⟩
  · simpa only [pm, hαmarg 0, hαmarg t₀, Icc.coe_zero, zero_mul, hγ.1, t₀, L,
      div_mul_cancel₀ r hL.ne'] using α.isCoupling_map_timeMarginal 0 t₀
  · simpa only [pm, hαmarg 0, hαmarg 1, Icc.coe_zero, Icc.coe_one, zero_mul, one_mul, hγ.1,
      hγ.2.1] using α.isCoupling_map_timeMarginal 0 1
  have hcongr : ∀ᵐ c ∂α, indP R p.toReal (c 0, c t₀) = ENNReal.ofReal (r / L) ^ p.toReal *
      indP (L.toNNReal * (R / r.toNNReal)) p.toReal (c 0, c 1) := hαgeo.mono fun c hc ↦ by
    have hd : dist (c 0) (c t₀) = r / L * dist (c 0) (c 1) := by
      simpa [Icc.coe_zero, t₀, abs_of_nonneg (div_nonneg hr.le hL.le)] using
        TauCeti.mem_geodesicPaths_iff.1 hc 0 t₀
    have hmem : R ≤ nndist (c 0) (c t₀) ↔ L.toNNReal * (R / r.toNNReal) ≤ nndist (c 0) (c 1) := by
      simp only [← NNReal.coe_le_coe, coe_nndist, NNReal.coe_mul, NNReal.coe_div,
        Real.coe_toNNReal _ hL.le, Real.coe_toNNReal _ hr.le, hd, ← div_le_iff₀' (div_pos hr hL),
        show (R : ℝ) / (r / L) = L * (R / r) by field_simp]
    by_cases h : R ≤ nndist (c 0) (c t₀) <;> simp [indP, h, ← hmem, edist_dist, hd,
      ENNReal.ofReal_mul (div_nonneg hr.le hL.le), ENNReal.mul_rpow_of_nonneg _ _ hq]
  rw [← lintegral_indicator (mSetP R), lintegral_map (mIndP R p.toReal)
      ((ContinuousMap.measurable_eval 0).prodMk (ContinuousMap.measurable_eval t₀)),
    lintegral_congr_ae hcongr, lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq
      ENNReal.ofReal_ne_top), ← lintegral_map (mIndP _ p.toReal)
      ContinuousMap.measurable_endpoints, lintegral_indicator (mSetP _), div_eq_mul_inv,
    ENNReal.ofReal_mul hr.le, ENNReal.mul_rpow_of_nonneg _ _ hq, mul_assoc]
private theorem geodesic_slice_tail_iff_normalized_tail {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞) (r : ℝ) (hr : 0 < r) (ω₀ : WassersteinSpace p X)
    (ω : ℕ → WassersteinSpace p X) (hdiv : Tendsto (fun n ↦ dist ω₀ (ω n)) atTop atTop)
    (μ : ℕ → ℝ → WassersteinSpace p X) (hμ : ∀ n, IsUnitSpeedGeodesic (μ n) ω₀ (ω n)) (y₀ : X) :
    TailVanish p.toReal (fun n ↦ pm (μ n r)) y₀ ↔ NormTailVanish ω₀ ω (fun n ↦ pm (ω n)) y₀ := by
  let c := ENNReal.ofReal r ^ p.toReal
  have hc_pos : 0 < c := ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr) ENNReal.ofReal_ne_top
  have hc_ne : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  choose ξ π hξ hπ hscale using fun n ↦ geodesic_slice_coupling_scaling hp1 hp hr (hμ n)
  have hξ_iff : TailVanish p.toReal (fun n ↦ pm (μ n r)) y₀ ↔ ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ R : ℝ≥0, ∀ᶠ n in atTop, ∫⁻ z in nndPair R, edist z.1 z.2 ^ p.toReal ∂(ξ n) ≤ ε := by
    simpa only [lintegral_swap_tail] using marginal_tail_iff_coupling_tail_of_tail p.toReal
      ENNReal.toReal_nonneg y₀ (fun n ↦ (hξ n).swap) fun _ hε ↦
      let ⟨R₀, hR₀⟩ := const_measure_tail ω₀ y₀ hε; ⟨R₀, .of_forall fun _ ↦ hR₀⟩
  refine hξ_iff.trans (Iff.trans ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
    (coupling_tail_scaling_invariant ω₀ ω hdiv π hπ y₀))
  · obtain ⟨R, hR⟩ := h (ε * c) (ENNReal.mul_pos hε.ne' hc_pos.ne')
    exact ⟨R / r.toNNReal, (hdiv.eventually_ge_atTop r |>.and hR).mono fun n ⟨hnσ, hn⟩ ↦
      (ENNReal.mul_le_mul_iff_right hc_pos.ne' hc_ne).1 (by rwa [hscale n hnσ R, mul_comm ε] at hn)⟩
  · obtain ⟨R, hR⟩ := h (ε / c) (ENNReal.div_pos hε.ne' hc_ne)
    exact ⟨R * r.toNNReal, (hdiv.eventually_ge_atTop r |>.and hR).mono fun n ⟨hnσ, hn⟩ ↦ by
      rw [hscale n hnσ (R * r.toNNReal), mul_div_cancel_right₀ _ (Real.toNNReal_pos.2 hr).ne']
      exact (mul_le_mul_right hn _).trans ENNReal.mul_div_le⟩

/-- Invariance of `SatisfiesRelCompactCSCondition` on `P_p(X)` under `σ > 0` and basepoint. -/
theorem satisfiesRelCompactCSCondition_wasserstein_invariant [LocallyCompactSpace X]
    [IsLengthSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞)
    (σ σ' : ℝ) (hσ : 0 < σ) (hσ' : 0 < σ') (ω₀ ω₀' : WassersteinSpace p X)
    (ω : ℕ → WassersteinSpace p X) (hdiv : Tendsto (fun n ↦ dist ω₀ (ω n)) atTop atTop)
    (μ ν : ℕ → ℝ → WassersteinSpace p X) (hμ : ∀ n, IsUnitSpeedGeodesic (μ n) ω₀ (ω n))
    (hν : ∀ n, IsUnitSpeedGeodesic (ν n) ω₀' (ω n)) :
    IsCompact (closure (Set.range fun n : {n : ℕ // σ ≤ dist ω₀ (ω n)} ↦ μ n.1 σ)) ↔
      IsCompact (closure (Set.range fun n : {n : ℕ // σ' ≤ dist ω₀' (ω n)} ↦ ν n.1 σ')) := by
  have : ProperSpace X := IsLengthSpace.properSpace_of_locallyCompactSpace
  obtain ⟨y₀⟩ : Nonempty X := Measure.nonempty_of_neZero (pm ω₀)
  have hdiv' := tendsto_dist_atTop_change ω₀ ω₀' hdiv
  have hcomp_iff (s : ℝ) a (γ : ℕ → ℝ → WassersteinSpace p X)
      (hda : Tendsto (fun n ↦ dist a (ω n)) atTop atTop) :
      IsCompact (closure (Set.range fun n : {n : ℕ // s ≤ dist a (ω n)} ↦ γ n.1 s)) ↔
        TailVanish p.toReal (fun n ↦ pm (γ n s)) y₀ := by
    rw [WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le hp y₀]
    refine ⟨fun h ε hε ↦ let ⟨R, hR⟩ := h ε hε; ⟨R, (hda.eventually_ge_atTop s).mono fun n hn ↦
        hR (γ n s) ⟨⟨n, hn⟩, rfl⟩⟩, fun h ε hε ↦ ?_⟩
    obtain ⟨R, hR⟩ := h ε hε; obtain ⟨N, hN⟩ := eventually_atTop.1 hR
    choose Rf hRf using fun k : Fin N ↦ const_measure_tail (γ k.1 s) y₀ hε
    refine ⟨max R (Finset.univ.sup Rf), fun ρ ⟨⟨n, _⟩, hn⟩ ↦ hn ▸ (lt_or_ge n N).elim (fun hlt ↦
        (lintegral_mono_set fun _ hy ↦ ((Finset.le_sup (f := Rf) (Finset.mem_univ ⟨n, hlt⟩)).trans
          (le_max_right _ _)).trans hy).trans (hRf ⟨n, hlt⟩)) fun hge ↦
      (lintegral_mono_set fun _ hy ↦ (le_max_left _ _).trans hy).trans (hN n hge)⟩
  rw [hcomp_iff σ ω₀ μ hdiv, hcomp_iff σ' ω₀' ν hdiv',
    geodesic_slice_tail_iff_normalized_tail hp1 hp σ hσ ω₀ ω hdiv μ hμ y₀,
    geodesic_slice_tail_iff_normalized_tail hp1 hp σ' hσ' ω₀' ω hdiv' ν hν y₀]
  exact ⟨normalized_moment_tail_basepoint_change ω₀ ω₀' ω hdiv y₀,
    normalized_moment_tail_basepoint_change ω₀' ω₀ ω hdiv' y₀⟩

/-- Invariance of `SatisfiesCSCondition` on `P_p(X)` under `σ > 0`, `ω₀`, and geodesics. -/
theorem satisfiesCSCondition_wasserstein_invariant [LocallyCompactSpace X] [IsLengthSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞) (σ σ' : ℝ) (hσ : 0 < σ) (hσ' : 0 < σ')
    (ω₀ ω₀' : WassersteinSpace p X) (ω : ℕ → WassersteinSpace p X)
    (hdiv : Tendsto (fun n ↦ dist ω₀ (ω n)) atTop atTop) (μ ν : ℕ → ℝ → WassersteinSpace p X)
    (hμ : ∀ n, IsUnitSpeedGeodesic (μ n) ω₀ (ω n)) (hν : ∀ n, IsUnitSpeedGeodesic (ν n) ω₀' (ω n)) :
    (∃ (z : WassersteinSpace p X) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ μ (φ k) σ) atTop (𝓝 z)) ↔
    (∃ (z' : WassersteinSpace p X) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ Tendsto (fun k ↦ ν (ψ k) σ') atTop (𝓝 z')) := by
  obtain ⟨y₀⟩ : Nonempty X := Measure.nonempty_of_neZero (pm ω₀)
  have hmp {r r'} (hr : 0 < r) (hr' : 0 < r') {a a'}
      (hda : Tendsto (fun n ↦ dist a (ω n)) atTop atTop)
      {g g' : ℕ → ℝ → WassersteinSpace p X} (hg : ∀ n, IsUnitSpeedGeodesic (g n) a (ω n))
      (hg' : ∀ n, IsUnitSpeedGeodesic (g' n) a' (ω n))
      (hcs : ∃ (z : _) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k ↦ g (φ k) r) atTop (𝓝 z)) :
      ∃ (z' : _) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (fun k ↦ g' (ψ k) r') atTop (𝓝 z') := by
    obtain ⟨_, φ, hφ, hlim⟩ := hcs
    have hdiv_φ := hda.comp hφ.tendsto_atTop; have hdiv'_φ := tendsto_dist_atTop_change a a' hdiv_φ
    have htail := (geodesic_slice_tail_iff_normalized_tail hp1 hp r' hr' a' (ω ∘ φ) hdiv'_φ
      (g' ∘ φ) (fun k ↦ hg' (φ k)) y₀).2 (normalized_moment_tail_basepoint_change a a' (ω ∘ φ)
      hdiv_φ y₀ ((geodesic_slice_tail_iff_normalized_tail hp1 hp r hr a (ω ∘ φ) hdiv_φ (g ∘ φ)
      (fun k ↦ hg (φ k)) y₀).1 ((tendsto_wasserstein_iff_weak_and_tail_at hp y₀).1 hlim).2))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hdiv'_φ.eventually_ge_atTop r')
    obtain ⟨z', χ, hχ, hweak⟩ := exists_subseq_weak_tendsto_of_isBounded (μ := fun k ↦ g' (φ k) r')
      ((((Set.finite_lt_nat N).image fun k ↦ g' (φ k) r').isBounded.union
        (Metric.isBounded_closedBall (x := a') (r := r'))).subset fun _ ⟨k, hk⟩ ↦ hk ▸
          (lt_or_ge k N).imp (fun h ↦ ⟨k, h, rfl⟩) fun h ↦ Metric.mem_closedBall_comm.2
            ((hg' (φ k)).dist_source_apply ⟨hr'.le, hN k h⟩).le)
    exact ⟨z', φ ∘ χ, hφ.comp hχ, (tendsto_wasserstein_iff_weak_and_tail_at hp y₀).2 ⟨hweak,
      fun ε hε ↦ let ⟨R, hR⟩ := htail ε hε; ⟨R, hχ.tendsto_atTop.eventually hR⟩⟩⟩
  exact ⟨hmp hσ hσ' hdiv hμ hν, hmp hσ' hσ (tendsto_dist_atTop_change ω₀ ω₀' hdiv) hν hμ⟩
end CSInvariance

/-! ### Non-Branching of `P_p(X)` -/
section Nonbranching
open scoped unitInterval
variable {X : Type*} [MetricSpace X]
private def reverseGeodesicPath (c : C(I, X)) : C(I, X) :=
  c.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩
private theorem reverseGeodesicPath_mem {c : C(I, X)} (hc : c ∈ geodesicPaths X) :
    reverseGeodesicPath c ∈ geodesicPaths X := TauCeti.mem_geodesicPaths_iff.2 fun s t ↦ by
  simpa [reverseGeodesicPath, unitInterval.coe_symm_eq, abs_sub_comm, dist_comm] using
    TauCeti.mem_geodesicPaths_iff.1 hc (σ s) (σ t)
private def rescaleTime (t₀ s : I) : I :=
  ⟨(s : ℝ) * t₀, mul_nonneg s.2.1 t₀.2.1, (mul_le_of_le_one_left t₀.2.1 s.2.2).trans t₀.2.2⟩
private def rescaleGeodesicPath (c : C(I, X)) (t₀ : I) : C(I, X) :=
  c.comp ⟨rescaleTime t₀, (continuous_subtype_val.mul continuous_const).subtype_mk _⟩
private theorem rescaleGeodesicPath_mem {c : C(I, X)} (hc : c ∈ geodesicPaths X) (t₀ : I) :
    rescaleGeodesicPath c t₀ ∈ geodesicPaths X := TauCeti.mem_geodesicPaths_iff.2 fun s t ↦ by
  change dist (c (rescaleTime t₀ s)) (c (rescaleTime t₀ t)) =
    |(s : ℝ) - t| * dist (c (rescaleTime t₀ 0)) (c (rescaleTime t₀ 1))
  rw [show rescaleTime t₀ 0 = 0 from Subtype.ext (zero_mul _), show rescaleTime t₀ 1 = t₀ from
    Subtype.ext (one_mul _), TauCeti.mem_geodesicPaths_iff.1 hc _ _,
    TauCeti.mem_geodesicPaths_iff.1 hc 0 t₀, Icc.coe_zero, zero_sub, abs_neg]
  simp only [rescaleTime, ← sub_mul, abs_mul, abs_of_nonneg t₀.2.1]; ring
private theorem midpoint_inj_of_isNonbranching_of_isCyclicallyMonotone
    (hX : (geodesicPaths X).IsNonbranchingGeodesics) {q : ℝ} (hq : 1 < q)
    {S : Set (X × X)} (hS : IsCyclicallyMonotone (fun z : X × X ↦ edist z.1 z.2 ^ q) S)
    {t₀ : I} (ht₀ : 0 < (t₀ : ℝ)) {c₁ c₂ : C(I, X)} (hc₁ : c₁ ∈ geodesicPaths X)
    (hc₂ : c₂ ∈ geodesicPaths X) (hm₁ : (c₁ 0, c₁ t₀) ∈ S) (hm₂ : (c₂ 0, c₂ t₀) ∈ S)
    (heq : c₁ ⟨(t₀ : ℝ) / 2, by linarith [t₀.2.1], by linarith [t₀.2.2]⟩ =
      c₂ ⟨(t₀ : ℝ) / 2, by linarith [t₀.2.1], by linarith [t₀.2.2]⟩) : c₁ = c₂ := by
  let halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let c₁' := rescaleGeodesicPath c₁ t₀; let c₂' := rescaleGeodesicPath c₂ t₀
  have hc₁' := rescaleGeodesicPath_mem hc₁ t₀; have hc₂' := rescaleGeodesicPath_mem hc₂ t₀
  have h01 (c : C(I, X)) : rescaleGeodesicPath c t₀ 0 = c 0 ∧ rescaleGeodesicPath c t₀ 1 = c t₀ :=
    ⟨congrArg c (Subtype.ext (zero_mul _)), congrArg c (Subtype.ext (one_mul _))⟩
  rw [← (h01 c₁).1, ← (h01 c₁).2] at hm₁; rw [← (h01 c₂).1, ← (h01 c₂).2] at hm₂
  have hhalf_eq : c₁' halfI = c₂' halfI := by
    change c₁ (rescaleTime t₀ halfI) = c₂ (rescaleTime t₀ halfI)
    rwa [show rescaleTime t₀ halfI = ⟨(t₀ : ℝ) / 2, by linarith [t₀.2.1], by linarith [t₀.2.2]⟩
      from Subtype.ext (by dsimp [rescaleTime, halfI]; ring)]
  have hd_eq {c : C(I, X)} (hc : c ∈ geodesicPaths X) {u v : I} (huv : u ≤ v) :
      dist (c u) (c v) = ((v : ℝ) - u) * dist (c 0) (c 1) := (TauCeti.mem_geodesicPaths_iff.1 hc u
    v).trans (by rw [abs_of_nonpos (sub_nonpos.2 (Subtype.coe_le_coe.2 huv)), neg_sub])
  have htri {u v : C(I, X)} (hu : u ∈ geodesicPaths X) (hv : v ∈ geodesicPaths X)
      (he : u halfI = v halfI) : dist (u 0) (v 1) ≤ 1 / 2 * dist (u 0) (u 1) +
      1 / 2 * dist (v 0) (v 1) := (dist_triangle _ (u halfI) _).trans_eq
    (by rw [hd_eq hu (unitInterval.nonneg halfI), he, hd_eq hv halfI.2.2]; dsimp [halfI]; ring)
  have hswap := hS.add_le_add_swap hm₁ hm₂; have hq0 : 0 ≤ q := zero_le_one.trans hq.le
  simp only [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq0] at hswap
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hswap
  have hp1 := Real.rpow_le_rpow dist_nonneg (htri hc₁' hc₂' hhalf_eq) hq0
  have hp2 :=
    Real.rpow_le_rpow dist_nonneg ((htri hc₂' hc₁' hhalf_eq.symm).trans_eq (add_comm _ _)) hq0
  have ha_eq : dist (c₁' 0) (c₁' 1) = dist (c₂' 0) (c₂' 1) := by_contra fun hne ↦ by
    have hs := (strictConvexOn_rpow hq).2 (mem_Ici.2 dist_nonneg) (mem_Ici.2 dist_nonneg) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hs; linarith
  have hdist_12 : dist (c₁' 0) (c₂' 1) = dist (c₁' 0) (c₁' 1) := by
    rw [← ha_eq] at hswap hp1 hp2; rw [← add_mul, add_halves, one_mul] at hp1 hp2
    exact Real.rpow_left_injOn (zero_lt_one.trans hq).ne' (mem_Ici.2 dist_nonneg)
      (mem_Ici.2 dist_nonneg) (by linarith)
  let cStar : C(I, X) := ⟨fun s : I ↦ if (s : ℝ) ≤ 1 / 2 then c₁' s else c₂' s,
    Continuous.if_le c₁'.continuous c₂'.continuous continuous_subtype_val continuous_const
      fun s hs ↦ by rw [show s = halfI from Subtype.ext hs, hhalf_eq]⟩
  have hcStar_le {s : I} (h : (s : ℝ) ≤ 1 / 2) : cStar s = c₁' s := by dsimp [cStar]; split_ifs; rfl
  have hcStar_ge {s : I} (h : 1 / 2 ≤ (s : ℝ)) : cStar s = c₂' s := by
    dsimp [cStar]; split_ifs with h'; exacts [by
      rw [show s = halfI from Subtype.ext (le_antisymm h' h), hhalf_eq], rfl]
  have hcStar : cStar ∈ geodesicPaths X := TauCeti.mem_geodesicPaths_iff_isGeodesicSegment.2
    (TauCeti.isGeodesicSegment_of_dist_le (IccExtend_left zero_le_one cStar)
      (IccExtend_right zero_le_one cStar) fun s hs t ht hst ↦ by
      rw [IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ ht, hcStar_le (s := 0) (by norm_num),
        hcStar_ge (s := 1) (by norm_num), hdist_12]
      rcases le_or_gt t (1 / 2) with ht_h | ht_h
      · rw [hcStar_le (hst.trans ht_h), hcStar_le ht_h, hd_eq hc₁' hst]
      · rcases le_or_gt s (1 / 2) with hs_h | hs_h
        · rw [hcStar_le hs_h, hcStar_ge ht_h.le]; exact (dist_triangle _ (c₁' halfI) _).trans_eq
            (by rw [hd_eq hc₁' hs_h, hhalf_eq, hd_eq hc₂' ht_h.le, ha_eq]; dsimp [halfI]; ring)
        · rw [hcStar_ge hs_h.le, hcStar_ge ht_h.le, hd_eq hc₂' hst, ha_eq])
  have hstar1 : cStar = c₁' :=
    hX.eq_of_eqOn_Iic hcStar hc₁' (by norm_num : 0 < (halfI : ℝ)) fun _ ↦ hcStar_le
  have hc12' : c₁' = c₂' := hstar1 ▸ ContinuousMap.ext fun s ↦ by
    simpa [reverseGeodesicPath] using congrArg (fun f : C(I, X) ↦ f (σ s)) (hX.eq_of_eqOn_Iic
      (reverseGeodesicPath_mem hcStar) (reverseGeodesicPath_mem hc₂') (by norm_num : 0 <
        (halfI : ℝ)) fun s hs ↦ hcStar_ge ((unitInterval.half_le_symm_iff s).2 hs))
  exact hX.eq_of_eqOn_Iic hc₁ hc₂ ht₀ fun u hu ↦ by
    let u' : I := ⟨(u : ℝ) / t₀, div_nonneg u.2.1 ht₀.le, (div_le_one ht₀).2 hu⟩
    have hu' : c₁ (rescaleTime t₀ u') = c₂ (rescaleTime t₀ u') := congrArg (fun f ↦ f u') hc12'
    rwa [show rescaleTime t₀ u' = u from Subtype.ext (div_mul_cancel₀ _ ht₀.ne')] at hu'

/-- For `1 < p < ∞` and Polish `X`, `X` is non-branching iff `P_p(X)` is non-branching. -/
theorem isNonbranchingGeodesics_wassersteinSpace_iff [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞) :
    (geodesicPaths X).IsNonbranchingGeodesics ↔
      (geodesicPaths (WassersteinSpace p X)).IsNonbranchingGeodesics := by
  have hq1 : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  refine ⟨fun hX ↦ Set.isNonbranchingGeodesics_iff.2 ⟨Subset.rfl, fun γ₁ hγ₁ γ₂ hγ₂ ⟨t₀, ht₀,
      hagree⟩ ↦ ?_⟩, fun hW ↦ Set.isNonbranchingGeodesics_iff.2 ⟨Subset.rfl, fun γ₁ hγ₁ γ₂ hγ₂
      ⟨t₀, ht₀, hagree⟩ ↦ ?_⟩⟩
  · have : Nonempty C(I, X) := ⟨ContinuousMap.const I (Measure.nonempty_of_neZero (pm (γ₁ 0))).some⟩
    have hplan {γ : C(I, WassersteinSpace p X)} (hγ : γ ∈ geodesicPaths (WassersteinSpace p X)) :
        ∃ η : Measure C(I, X), IsProbabilityMeasure η ∧ (∀ᵐ c ∂η, c ∈ geodesicPaths X) ∧
          (∀ t : I, η.timeMarginal t = pm (γ t)) ∧ IsOptimalCoupling (fun z : X × X ↦
            edist z.1 z.2 ^ p.toReal) (η.map fun c ↦ (c 0, c t₀)) (pm (γ 0)) (pm (γ t₀)) := by
      obtain ⟨η, hηp, hηgeo, hηmarg, hηopt⟩ :=
        WassersteinSpace.exists_ae_mem_geodesicPaths_of_isGeodesicSegment hp1 hp
          (TauCeti.mem_geodesicPaths_iff_isGeodesicSegment.1 hγ)
      have hm t : η.timeMarginal t = pm (γ t) := by rw [hηmarg t, IccExtend_val]
      refine ⟨η, hηp, hηgeo, hm, by
        simpa only [hm 0, hm t₀] using TauCeti.isOptimalCoupling_map_timeMarginal hηgeo Fact.out hp
          (hm 0 ▸ hm 1 ▸ hηopt) (hm 0 ▸ hm 1 ▸ WassersteinSpace.wassersteinEDist_ne_top
            measurable_edist _ _) 0 t₀⟩
    obtain ⟨η₁, hη₁p, hη₁geo, hm₁, hopt₁⟩ := hplan hγ₁
    obtain ⟨η₂, _, hη₂geo, hm₂, hopt₂⟩ := hplan hγ₂
    rw [← hagree 0 (unitInterval.nonneg t₀), ← hagree t₀ le_rfl] at hopt₂
    let π := (2⁻¹ : ℝ≥0) • (η₁.map fun c ↦ (c 0, c t₀)) + (2⁻¹ : ℝ≥0) • (η₂.map fun c ↦ (c 0, c t₀))
    have hS := (hopt₁.smul_add_smul hopt₂ (by norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1)
      ).isCyclicallyMonotone_support (ENNReal.continuous_rpow_const.comp continuous_edist)
      ((TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist (zero_lt_one.trans hp1).ne'
        hp (pm (γ₁ 0)) (pm (γ₁ t₀))).symm ▸ ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
          (WassersteinSpace.wassersteinEDist_ne_top measurable_edist (γ₁ 0) (γ₁ t₀)))
    let tMid : I := ⟨(t₀ : ℝ) / 2, by linarith [t₀.2.1], by linarith [t₀.2.2]⟩
    have hκ (η : Measure C(I, X)) (hm : η.timeMarginal tMid = pm (γ₁ tMid)) :
        IsCoupling (η.map fun c ↦ (c tMid, c)) (pm (γ₁ tMid)) η :=
      TauCeti.isCoupling_map_prodMk_of_measurePreserving ⟨ContinuousMap.measurable_eval tMid,
        by rw [← Measure.timeMarginal_def, hm]⟩ (MeasurePreserving.id η)
    let R : Set (X × C(I, X)) := (Prod.snd ⁻¹' geodesicPaths X ∩
        (fun q : X × C(I, X) ↦ (q.2 0, q.2 t₀)) ⁻¹' π.support) ∩ {q | q.2 tMid = q.1}
    have hR_closed : IsClosed R := ((TauCeti.isClosed_geodesicPaths.preimage continuous_snd).inter
        (Measure.isClosed_support.preimage (((continuous_eval_const 0).comp
          continuous_snd).prodMk ((continuous_eval_const t₀).comp continuous_snd)))).inter
        (isClosed_eq ((continuous_eval_const tMid).comp continuous_snd) continuous_fst)
    have hR_of (η : Measure C(I, X)) (hgeo : ∀ᵐ c ∂η, c ∈ geodesicPaths X)
        (hle : (2⁻¹ : ℝ≥0) • (η.map fun c ↦ (c 0, c t₀)) ≤ π) :
        ∀ᵐ q ∂(η.map fun c ↦ (c tMid, c)), q ∈ R := (ae_map_iff (p := (· ∈ R))
      ((ContinuousMap.measurable_eval tMid).prodMk measurable_id).aemeasurable
      hR_closed.measurableSet).2 ((hgeo.and ((ae_map_iff ((ContinuousMap.measurable_eval 0).prodMk
        (ContinuousMap.measurable_eval t₀)).aemeasurable Measure.isClosed_support.measurableSet).1
        ((Measure.ae_ennreal_smul_measure_iff (ENNReal.coe_ne_zero.2 (by norm_num))).1
          (ae_mono (Measure.coe_nnreal_smul _ _ ▸ hle) Measure.support_mem_ae)))).mono
      fun _ ⟨hc, hcs⟩ ↦ ⟨⟨hc, hcs⟩, rfl⟩)
    have : IsProbabilityMeasure η₁ := hη₁p; have hκ₁ := hκ η₁ (hm₁ tMid)
    have hκ₂ := hκ η₂ ((hm₂ tMid).trans (congrArg pm (hagree tMid (half_le_self t₀.2.1))).symm)
    have hη_eq : η₁ = η₂ := hκ₁.snd_eq ▸ hκ₂.snd_eq ▸ congrArg Measure.snd
      (IsCoupling.eq_of_ae_mem_of_subsingleton hκ₁ hκ₂
        (hR_of η₁ hη₁geo (Measure.le_iff.2 fun _ _ ↦ le_self_add))
        (hR_of η₂ hη₂geo (Measure.le_iff.2 fun _ _ ↦ le_add_self)) (.of_forall fun _ _ hc₁ _ hc₂ ↦
          midpoint_inj_of_isNonbranching_of_isCyclicallyMonotone hX hq1 hS ht₀
            hc₁.1.1 hc₂.1.1 hc₁.1.2 hc₂.1.2 (hc₁.2.trans hc₂.2.symm)))
    exact ContinuousMap.ext fun t ↦ WassersteinSpace.ext
      (ProbabilityMeasure.toMeasure_injective ((hm₁ t).symm.trans (hη_eq ▸ hm₂ t)))
  · have hiso := isometry_diracWasserstein (Y := X) (p := p)
    let δ : C(X, _) := ⟨diracWasserstein p, hiso.continuous⟩
    have hlift {γ : C(I, X)} (hγ : γ ∈ geodesicPaths X) :
        δ.comp γ ∈ geodesicPaths (WassersteinSpace p X) := TauCeti.mem_geodesicPaths_iff.2
      fun s t ↦ (hiso.dist_eq (γ s) (γ t)).trans ((TauCeti.mem_geodesicPaths_iff.1 hγ s t).trans
        (congrArg (|(s : ℝ) - t| * ·) (hiso.dist_eq (γ 0) (γ 1)).symm))
    exact ContinuousMap.ext fun t ↦ hiso.injective (congrArg (fun f ↦ f t) (hW.eq_of_eqOn_Iic
      (hlift hγ₁) (hlift hγ₂) ht₀ fun s hs ↦ by simp only [ContinuousMap.comp_apply, hagree s hs]))
end Nonbranching
end Papers.arxiv_2311_10618
