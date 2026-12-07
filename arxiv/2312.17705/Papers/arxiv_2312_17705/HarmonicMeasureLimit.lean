module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, Erik Wu, "Online minimum
   search for Brownian motion and the Cauchy process: Multiple approaches", arXiv:2312.17705,
   https://arxiv.org/abs/2312.17705. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.JordanHarmonicMeasure
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2312_17705.ReflectedPullback
public import Papers.arxiv_2312_17705.SlitDiscMap
public import Papers.arxiv_2312_17705.WalkStrip

import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
import Mathlib.Analysis.Complex.Harmonic.Analytic
import TauCeti.Probability.Process.HittingTime

/-!
# Jordan Harmonic Measure Equivalences, Reflected Brownian Exit, and Edge-Limit Convergence

This module formalizes the Section 4 introductory harmonic-measure characterizations and
Section 4.1 reflected Brownian motion hitting distribution limit of Starr and Wu (2023):
* the three classical characterizations of Jordan domain harmonic measure `ω(·, 𝒰, z)` via the
  unit-circle pullback formula, the unique solution to the Dirichlet problem on `𝒰`, and the
  exit distribution of planar Brownian motion from `𝒰`;
* the reflected Brownian motion hitting time `τ̃(Γ) = min {t : ℛ(B_t) ∈ Γ}` (identified with the
  first exit time from `reflectedStripDomain w`), its almost-sure finiteness, the reflected
  harmonic measure `reflectedStripHarmonicMeasure w z` (`ω̃(·, Γ, z)`), its expectation formula
  `∫ ζ, f ζ ∂reflectedStripHarmonicMeasure w z = stripHarmonicPullback w (canonicalStripMap w) f z`,
  and universality across arbitrary two-dimensional Brownian motions;
* weak convergence of `reflectedStripHarmonicMeasure w z` to `arcsineEdgeLimitMeasure w` as
  `|z| → ∞` within `stripDomain w` (and along vertical rays `x + i y` as `y → -∞`);
* the mixed Dirichlet–Neumann boundary value problem on `stripDomain w`, the edge harmonic
  weights `edgeHarmonicWeight w k` summing to `1`, bisection Strategies 1 and 2, and the
  inverse-temperature rescaling `BridgeWalk.scale`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2312_17705

open Bornology Complex Filter Function InnerProductSpace MeasureTheory Metric ProbabilityTheory
  Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped BoundedContinuousFunction ComplexConjugate ENNReal NNReal

/-! ## Section 1: Jordan Domain Harmonic Measure Equivalences -/

/-- **Conformal unit-circle pullback formula** for Jordan harmonic measure `ω(·, 𝒰, φ(0))`:
integration against `jordanHarmonicMeasure 𝒰 z` equals the normalized circle integral under any
Carathéodory map `φ` centered at `z`. -/
theorem jordanHarmonicMeasure_circle_formula {𝒰 : Set ℂ} {z : ℂ} {φ : ℂ → ℂ}
    (hφ : Complex.IsCaratheodoryMap 𝒰 z φ) (f : ℂ → ℝ) :
    ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (φ (Complex.unitCircleParam θ)) :=
  integral_jordanHarmonicMeasure_eq_circleAverage hφ f

/-- **Borel-set circle-pullback formula** `ω(E, 𝒰, φ(0)) = (2π)⁻¹ ∫_0^{2π} 𝟏_E(φ(e^{iθ})) dθ`. -/
theorem jordanHarmonicMeasure_real_apply_eq {𝒰 : Set ℂ} {z : ℂ} {φ : ℂ → ℂ}
    (hφ : Complex.IsCaratheodoryMap 𝒰 z φ) {E : Set ℂ} (hE : MeasurableSet E) :
    (jordanHarmonicMeasure 𝒰 z).real E =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), E.indicator (fun _ => (1 : ℝ))
          (φ (Complex.unitCircleParam θ)) := by
  rw [← integral_indicator_one hE, jordanHarmonicMeasure_circle_formula hφ]
  rfl

/-- **Dirichlet problem characterization** of Jordan harmonic measure: for continuous boundary
data `f` on `frontier 𝒰`, `ψ(z) = ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z` is the unique harmonic
function on `𝒰` extending continuously to `f` on `frontier 𝒰`. -/
theorem jordanHarmonicMeasure_dirichlet_solution {𝒰 : Set ℂ} (h𝒰 : TauCeti.IsJordanDomain 𝒰)
    {f : ℂ → ℝ} (hf : ContinuousOn f (frontier 𝒰)) :
    HarmonicOnNhd (fun z => ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z) 𝒰 ∧
      (∀ ζ ∈ frontier 𝒰,
        Tendsto (fun z => ∫ ξ, f ξ ∂jordanHarmonicMeasure 𝒰 z) (𝓝[𝒰] ζ) (𝓝 (f ζ))) ∧
      (∀ u : ℂ → ℝ, HarmonicOnNhd u 𝒰 → ContinuousOn u (closure 𝒰) →
        EqOn u f (frontier 𝒰) →
          EqOn u (fun z => ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z) 𝒰) :=
  ⟨harmonicOnNhd_integral_jordanHarmonicMeasure h𝒰 hf,
    fun _ hζ => tendsto_integral_jordanHarmonicMeasure_frontier h𝒰 hf hζ,
    fun _ hu_harm hu_cont hu_bdry =>
      eqOn_integral_jordanHarmonicMeasure_of_harmonicOnNhd h𝒰 hu_harm hu_cont hu_bdry⟩

/-- **Planar Brownian exit characterization** of Jordan harmonic measure: the exit distribution
from `𝒰` of a two-dimensional Brownian motion started at `z ∈ 𝒰` equals
`jordanHarmonicMeasure 𝒰 z`. -/
theorem jordanHarmonicMeasure_brownian_exit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {𝒰 : Set ℂ} (h𝒰 : TauCeti.IsJordanDomain 𝒰) {z : ℂ} (hz : z ∈ 𝒰) :
    P.map (fun ω => z + Complex.complexToEuclidean2.symm (planarBM W
      ((firstExitTime (fun t ω' => z + Complex.complexToEuclidean2.symm (planarBM W t ω'))
        𝒰 ω).untopD 0) ω)) = jordanHarmonicMeasure 𝒰 z :=
  hW.map_stopped_firstExitTime_eq_jordanHarmonicMeasure h𝒰 hz

/-! ## Section 2: Reflected Brownian Motion Hitting Time and Harmonic Measure `ω̃(·, Γ, z)` -/

/-- For a continuous planar path starting inside `reflectedStripDomain w`, the first exit time
from `reflectedStripDomain w` coincides with the first hitting time `τ̃(Γ)` of `topArc w` by
the reflected path `t ↦ stripReflect (X t ω)`. -/
theorem firstExitTime_reflectedStripDomain_eq_hittingAfter_topArc {Ω : Type*} {w : BridgeWalk}
    {X : ℝ≥0 → Ω → ℂ} {ω : Ω} (hcont : Continuous (X · ω))
    (h0 : X 0 ω ∈ reflectedStripDomain w) :
    firstExitTime X (reflectedStripDomain w) ω =
      hittingAfter (fun t ω' => stripReflect (X t ω')) (topArc w) 0 ω := by
  have isClosed_top : IsClosed (topArc w) := by
    have hset : topArc w =
        {z : ℂ | 0 ≤ z.re} ∩ ({z : ℂ | z.re ≤ 1} ∩ {z : ℂ | z.im = w.interp z.re}) := by
      ext z; simp [mem_topArc_iff]
    rw [hset]
    exact (isClosed_le continuous_const continuous_re).inter
      ((isClosed_le continuous_re continuous_const).inter
        (isClosed_eq continuous_im (w.continuous_interp.comp continuous_re)))
  have hle_iff : ∀ t : ℝ≥0,
      firstExitTime X (reflectedStripDomain w) ω ≤ (t : WithTop ℝ≥0) ↔
        hittingAfter (fun t ω' => stripReflect (X t ω')) (topArc w) 0 ω ≤ (t : WithTop ℝ≥0) := by
    intro t
    rw [firstExitTime_le_iff_of_isOpen (isOpen_reflectedStripDomain w) hcont t,
      isClosed_top.hittingAfter_le_iff (X := fun t ω' => stripReflect (X t ω'))
        (continuous_stripReflect.comp hcont) (a := 0) (t := t)]
    constructor
    · rintro ⟨u, hu_le, hu_not⟩
      let g : ℝ≥0 → ℝ := fun s => (X s ω).im - w.interp (foldStrip (X s ω).re)
      have hg_cont : Continuous g :=
        (continuous_im.comp hcont).sub
          (w.continuous_interp.comp (continuous_foldStrip.comp (continuous_re.comp hcont)))
      have hg0 : g 0 ≤ 0 := sub_nonpos.mpr (mem_reflectedStripDomain_iff.mp h0).le
      have hgu : 0 ≤ g u := sub_nonneg.mpr (not_lt.mp (by simpa [mem_reflectedStripDomain_iff]
        using hu_not))
      obtain ⟨s, hs_mem, hgs⟩ :=
        intermediate_value_Icc zero_le hg_cont.continuousOn ⟨hg0, hgu⟩
      refine ⟨s, ⟨hs_mem.1, hs_mem.2.trans hu_le⟩, ?_⟩
      rw [stripReflect_mem_topArc_iff]
      exact sub_eq_zero.mp hgs
    · rintro ⟨u, hu_mem, hu_top⟩
      refine ⟨u, hu_mem.2, ?_⟩
      rw [mem_reflectedStripDomain_iff, not_lt]
      exact ((stripReflect_mem_topArc_iff w _).mp hu_top).ge
  cases ha : firstExitTime X (reflectedStripDomain w) ω with
  | top =>
    cases hb : hittingAfter (fun t ω' => stripReflect (X t ω')) (topArc w) 0 ω with
    | top => rfl
    | coe r =>
      have h1 := (hle_iff r).mpr (by rw [hb])
      rw [ha] at h1
      exact absurd h1 (WithTop.not_top_le_coe r)
  | coe r =>
    have h1 := (hle_iff r).mp (by rw [ha])
    cases hb : hittingAfter (fun t ω' => stripReflect (X t ω')) (topArc w) 0 ω with
    | top =>
      rw [hb] at h1
      exact absurd h1 (WithTop.not_top_le_coe r)
    | coe s =>
      have hrs : s ≤ r := WithTop.coe_le_coe.mp (hb ▸ h1)
      have h2 := (hle_iff s).mpr (by rw [hb])
      rw [ha] at h2
      exact congrArg ((↑) : ℝ≥0 → WithTop ℝ≥0) (le_antisymm (WithTop.coe_le_coe.mp h2) hrs)

/-- When a continuous path starting in `reflectedStripDomain w` exits in finite time, the
reflected exit location lies on `topArc w`. -/
theorem stripReflect_stopped_mem_topArc_of_lt_top {Ω : Type*} {w : BridgeWalk}
    {X : ℝ≥0 → Ω → ℂ} {ω : Ω} (hcont : Continuous (X · ω))
    (h0 : X 0 ω ∈ reflectedStripDomain w)
    (hτ : firstExitTime X (reflectedStripDomain w) ω < ⊤) :
    stripReflect (X ((firstExitTime X (reflectedStripDomain w) ω).untopD 0) ω) ∈ topArc w := by
  have hfr := mem_frontier_of_firstExitTime_lt_top (isOpen_reflectedStripDomain w) hcont h0 hτ
  rw [frontier_reflectedStripDomain] at hfr
  exact (stripReflect_mem_topArc_iff w _).mpr hfr

/-- A planar Brownian motion started at `z ∈ reflectedStripDomain w` exits
`reflectedStripDomain w` in finite time almost surely. -/
theorem IsIndepBrownian.ae_firstExitTime_reflectedStripDomain_lt_top {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) (w : BridgeWalk) {z : ℂ} (hz : z ∈ reflectedStripDomain w) :
    ∀ᵐ ω ∂P, firstExitTime (fun t ω' => z + Complex.complexToEuclidean2.symm (planarBM W t ω'))
      (reflectedStripDomain w) ω < ⊤ := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  obtain ⟨W', ℱ, _, hW'_filt, hW'_cont, hW'_zero, _, hWW'⟩ := hW.exists_clean_filtered_version
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn w.continuous_interp.continuousOn
  let M : ℝ := max M₀ 0 + 1
  have hM_bound : ∀ ζ : ℂ, w.interp (foldStrip ζ.re) < M := fun ζ => by
    have hle : w.interp (foldStrip ζ.re) ≤ M₀ :=
      (le_abs_self _).trans (hM₀ _ (foldStrip_mem_Icc ζ.re))
    dsimp [M]
    linarith [le_max_left M₀ 0]
  have hzM : z.im < M := (mem_reflectedStripDomain_iff.mp hz).trans (hM_bound z)
  let a : ℝ := M - z.im
  have ha : 0 < a := sub_pos.mpr hzM
  have hprob :=
    TauCeti.Probability.IsFilteredPreBrownianReal.prob_levelPassageTime_driftedBrownian_lt_top
      (hW'_filt.coord_isFilteredPreBrownianReal 1) (hW'_cont 1) (hW'_zero 1) (le_refl (0 : ℝ)) ha
  rw [driftedBrownian_zero_one] at hprob
  have hmeas_τ₁ : MeasurableSet {ω | levelPassageTime (W' 1) a ω < ⊤} :=
    measurableSet_lt
      (measurable_levelPassageTime (fun t => (hW'_filt.2.2.1 1 t).mono (ℱ.le t) le_rfl)
        (hW'_cont 1) a)
      measurable_const
  have hae_τ₁ : ∀ᵐ ω ∂P, levelPassageTime (W' 1) a ω < ⊤ := by
    rw [ae_iff]
    have hcompl : {ω | ¬levelPassageTime (W' 1) a ω < ⊤} =
        {ω | levelPassageTime (W' 1) a ω < ⊤}ᶜ := rfl
    rw [hcompl, measure_compl hmeas_τ₁ (measure_ne_top P _), hprob, measure_univ, tsub_self]
  filter_upwards [hae_τ₁, hWW'] with ω hτ₁ hW_eq
  let t₀ : ℝ≥0 := (levelPassageTime (W' 1) a ω).untopD 0
  have hhit : W' 1 t₀ ω = a :=
    (levelPassageTime_spec_of_lt_top (hW'_cont 1 ω) (by rw [hW'_zero 1 ω]; exact ha.le) hτ₁).1
  have him : (z + Complex.complexToEuclidean2.symm (planarBM W t₀ ω)).im = M := by
    simp only [add_im, Complex.complexToEuclidean2_symm_apply, ofReal_im, ofReal_re, mul_im,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, planarBM_apply,
      hW_eq 1 t₀, hhit, a]
    ring
  have hnot :
      (z + Complex.complexToEuclidean2.symm (planarBM W t₀ ω)) ∉ reflectedStripDomain w := by
    rw [mem_reflectedStripDomain_iff, him]
    exact not_lt.mpr (hM_bound _).le
  exact lt_of_le_of_lt (firstExitTime_le_of_notMem hnot) (WithTop.coe_lt_top t₀)

/-- Reflected Brownian hitting distribution `ω̃(·, Γ, z)` on `topArc w`, defined via the
canonical planar Brownian motion `piGluedWienerProcess (Fin 2)` under
`piGluedWienerMeasure (Fin 2)`. -/
noncomputable def reflectedStripHarmonicMeasure (w : BridgeWalk) (z : ℂ) : Measure ℂ :=
  (piGluedWienerMeasure (Fin 2)).map (fun ω =>
    stripReflect (z + Complex.complexToEuclidean2.symm (planarBM (piGluedWienerProcess (Fin 2))
      ((firstExitTime (fun t ω' => z + Complex.complexToEuclidean2.symm
        (planarBM (piGluedWienerProcess (Fin 2)) t ω'))
        (reflectedStripDomain w) ω).untopD 0) ω)))

theorem reflectedStripHarmonicMeasure_def (w : BridgeWalk) (z : ℂ) :
    reflectedStripHarmonicMeasure w z =
      (piGluedWienerMeasure (Fin 2)).map (fun ω =>
        stripReflect (z + Complex.complexToEuclidean2.symm (planarBM (piGluedWienerProcess (Fin 2))
          ((firstExitTime (fun t ω' => z + Complex.complexToEuclidean2.symm
            (planarBM (piGluedWienerProcess (Fin 2)) t ω'))
            (reflectedStripDomain w) ω).untopD 0) ω))) := by rfl

private lemma isClosed_topArc_aux (w : BridgeWalk) : IsClosed (topArc w) := by
  have hset : topArc w =
      {z : ℂ | 0 ≤ z.re} ∩ ({z : ℂ | z.re ≤ 1} ∩ {z : ℂ | z.im = w.interp z.re}) := by
    ext z; simp [mem_topArc_iff]
  rw [hset]
  exact (isClosed_le continuous_const continuous_re).inter
    ((isClosed_le continuous_re continuous_const).inter
      (isClosed_eq continuous_im (w.continuous_interp.comp continuous_re)))

private lemma isCompact_topArc_aux (w : BridgeWalk) : IsCompact (topArc w) := by
  have hφ := isStripConformalMap_canonicalStripMap w
  rw [← hφ.bijOn_topArc.image_eq]
  exact isCompact_Icc.image_of_continuousOn
    (hφ.continuousOn.comp continuous_ofReal.continuousOn fun _ _ => by simp)

private theorem isIndepBrownian_reflected_exit_law {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    (w : BridgeWalk) {z : ℂ} (hz : z ∈ reflectedStripDomain w) :
    IsProbabilityMeasure (P.map (fun ω => stripReflect
      (z + Complex.complexToEuclidean2.symm (planarBM W
        ((firstExitTime (fun t ω' => z + Complex.complexToEuclidean2.symm (planarBM W t ω'))
          (reflectedStripDomain w) ω).untopD 0) ω)))) ∧
      (∀ᵐ ζ ∂(P.map (fun ω => stripReflect
        (z + Complex.complexToEuclidean2.symm (planarBM W
          ((firstExitTime (fun t ω' => z + Complex.complexToEuclidean2.symm (planarBM W t ω'))
            (reflectedStripDomain w) ω).untopD 0) ω)))), ζ ∈ topArc w) ∧
      (∀ {f : ℂ → ℝ}, ContinuousOn f (topArc w) →
        ∫ ζ, f ζ ∂(P.map (fun ω => stripReflect
          (z + Complex.complexToEuclidean2.symm (planarBM W
            ((firstExitTime (fun t ω' => z + Complex.complexToEuclidean2.symm (planarBM W t ω'))
              (reflectedStripDomain w) ω).untopD 0) ω)))) =
          stripHarmonicPullback w (canonicalStripMap w) f z) := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  obtain ⟨W', ℱ, hW'_ind, hW'_filt, hW'_cont, hW'_zero, _, hWW'⟩ := hW.exists_clean_filtered_version
  let zE : EuclideanSpace ℝ (Fin 2) := Complex.complexToEuclidean2 z
  let Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := euclideanDisplacedProcess zE W'
  let X : ℝ≥0 → Ω → ℂ := fun t ω => Complex.complexToEuclidean2.symm (Y t ω)
  let Xorig : ℝ≥0 → Ω → ℂ := fun t ω => z + Complex.complexToEuclidean2.symm (planarBM W t ω)
  have hY_cont : ∀ ω, Continuous (Y · ω) :=
    fun ω => continuous_euclideanDisplacedProcess zE fun i => hW'_cont i ω
  have hX_cont : ∀ ω, Continuous (X · ω) :=
    fun ω => Complex.complexToEuclidean2.symm.continuous.comp (hY_cont ω)
  have hY_zero : ∀ ω, Y 0 ω = zE :=
    fun ω => euclideanDisplacedProcess_zero_of_eq_zero zE fun i => hW'_zero i ω
  have hX_zero : ∀ ω, X 0 ω = z := fun ω => by simp [X, hY_zero ω, zE]
  have hY_adp : Adapted ℱ Y := adapted_euclideanDisplacedProcess zE fun i => hW'_filt.2.2.1 i
  have hX_adp : Adapted ℱ X :=
    fun t => Complex.complexToEuclidean2.symm.continuous.measurable.comp (hY_adp t)
  let U : Set ℂ := reflectedStripDomain w
  have hUo : IsOpen U := isOpen_reflectedStripDomain w
  let τ : Ω → WithTop ℝ≥0 := firstExitTime X U
  have hτ_st : IsStoppingTime ℱ τ := hX_adp.isStoppingTime_firstExitTime hX_cont hUo
  let Z : Ω → ℂ := fun ω => stripReflect (X ((τ ω).untopD 0) ω)
  have hZ_meas : Measurable Z :=
    continuous_stripReflect.measurable.comp
      ((measurable_stopped_untopD hX_adp hX_cont hτ_st).mono hτ_st.measurableSpace_le le_rfl)
  have hae_Z : (fun ω => stripReflect (Xorig ((firstExitTime Xorig U ω).untopD 0) ω)) =ᵐ[P] Z := by
    filter_upwards [hWW'] with ω hω
    have hpath : ∀ t, Xorig t ω = X t ω := fun t => by
      have hYt : Y t ω = Complex.complexToEuclidean2 z + planarBM W t ω := by
        ext i
        simp [Y, zE, euclideanDisplacedProcess_apply, planarBM_apply, hω i t]
      simp only [X, Xorig, hYt, map_add, Complex.complexToEuclidean2.symm_apply_apply]
    have htime : firstExitTime Xorig U ω = τ ω := by
      simp only [τ, firstExitTime_apply]
      simp_rw [hpath]
    simp only [Z, htime, hpath]
  have hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤ := by
    filter_upwards [IsIndepBrownian.ae_firstExitTime_reflectedStripDomain_lt_top hW w hz, hWW']
      with ω hfin hω
    have hpath : ∀ t, Xorig t ω = X t ω := fun t => by
      have hYt : Y t ω = Complex.complexToEuclidean2 z + planarBM W t ω := by
        ext i
        simp [Y, zE, euclideanDisplacedProcess_apply, planarBM_apply, hω i t]
      simp only [X, Xorig, hYt, map_add, Complex.complexToEuclidean2.symm_apply_apply]
    have htime : firstExitTime Xorig U ω = τ ω := by
      simp only [τ, firstExitTime_apply]
      simp_rw [hpath]
    rwa [← htime]
  have hZ_top : ∀ᵐ ω ∂P, Z ω ∈ topArc w := by
    filter_upwards [hτ_fin] with ω hfin
    exact stripReflect_stopped_mem_topArc_of_lt_top (hX_cont ω) (by rw [hX_zero ω]; exact hz) hfin
  have hmap_eq : P.map (fun ω => stripReflect (Xorig ((firstExitTime Xorig U ω).untopD 0) ω)) =
      P.map Z := Measure.map_congr hae_Z
  have hprob : IsProbabilityMeasure
      (P.map (fun ω => stripReflect (Xorig ((firstExitTime Xorig U ω).untopD 0) ω))) := by
    rw [hmap_eq]
    exact ⟨by rw [Measure.map_apply hZ_meas .univ, preimage_univ, measure_univ]⟩
  have hae_map : ∀ᵐ ζ ∂(P.map (fun ω => stripReflect
      (Xorig ((firstExitTime Xorig U ω).untopD 0) ω))), ζ ∈ topArc w := by
    rw [hmap_eq]
    exact (ae_map_iff hZ_meas.aemeasurable (isClosed_topArc_aux w).measurableSet).mpr hZ_top
  refine ⟨hprob, hae_map, fun {f} hf => ?_⟩
  have hrestrict : (P.map Z).restrict (topArc w) = P.map Z :=
    Measure.restrict_eq_self_of_ae_mem (hmap_eq ▸ hae_map)
  have hf_aesm : AEStronglyMeasurable f (P.map Z) := by
    rw [← hrestrict]
    exact hf.aestronglyMeasurable (isClosed_topArc_aux w).measurableSet
  rw [hmap_eq, integral_map hZ_meas.aemeasurable hf_aesm]
  let φ := canonicalStripMap w
  have hφ := isStripConformalMap_canonicalStripMap w
  let ψ : ℂ → ℝ := stripHarmonicPullback w φ f
  have hψ_harm : HarmonicOnNhd ψ U := harmonicOnNhd_stripHarmonicPullback hφ hf
  have hψ_cont : ContinuousOn ψ (closure U) := continuousOn_stripHarmonicPullback hφ hf
  let δ : ℝ := w.interp (foldStrip z.re) - z.im
  have hδ : 0 < δ := sub_pos.mpr (mem_reflectedStripDomain_iff.mp hz)
  let Vm : ℕ → Set ℂ := fun m =>
    {ζ : ℂ | |(ζ - z).re| < (m : ℝ) + 1 ∧ |(ζ - z).im| < (m : ℝ) + 1 ∧
      ζ.im < w.interp (foldStrip ζ.re) - δ / ((m : ℝ) + 2)}
  let VmE : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun m => Complex.complexToEuclidean2 '' Vm m
  have hVm_open (m : ℕ) : IsOpen (Vm m) := by
    have h1 : IsOpen {ζ : ℂ | |(ζ - z).re| < (m : ℝ) + 1} :=
      isOpen_lt (continuous_abs.comp (continuous_re.comp (continuous_id.sub continuous_const)))
        continuous_const
    have h2 : IsOpen {ζ : ℂ | |(ζ - z).im| < (m : ℝ) + 1} :=
      isOpen_lt (continuous_abs.comp (continuous_im.comp (continuous_id.sub continuous_const)))
        continuous_const
    have h3 : IsOpen {ζ : ℂ | ζ.im < w.interp (foldStrip ζ.re) - δ / ((m : ℝ) + 2)} :=
      isOpen_lt continuous_im
        ((w.continuous_interp.comp (continuous_foldStrip.comp continuous_re)).sub continuous_const)
    simpa only [Vm, Set.ofPred_and] using h1.inter (h2.inter h3)
  have hVm_bdd (m : ℕ) : Bornology.IsBounded (Vm m) := by
    refine (isBounded_closedBall (x := z) (r := 2 * ((m : ℝ) + 1))).subset fun ζ hζ => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hle := Complex.norm_le_abs_re_add_abs_im (ζ - z)
    linarith [hζ.1, hζ.2.1]
  have hVm_cl_sub (m : ℕ) : closure (Vm m) ⊆ U := by
    let Km : Set ℂ :=
      {ζ : ℂ | |(ζ - z).re| ≤ (m : ℝ) + 1 ∧ |(ζ - z).im| ≤ (m : ℝ) + 1 ∧
        ζ.im ≤ w.interp (foldStrip ζ.re) - δ / ((m : ℝ) + 2)}
    have hKm_cl : IsClosed Km := by
      have h1 : IsClosed {ζ : ℂ | |(ζ - z).re| ≤ (m : ℝ) + 1} :=
        isClosed_le (continuous_abs.comp (continuous_re.comp (continuous_id.sub continuous_const)))
          continuous_const
      have h2 : IsClosed {ζ : ℂ | |(ζ - z).im| ≤ (m : ℝ) + 1} :=
        isClosed_le (continuous_abs.comp (continuous_im.comp (continuous_id.sub continuous_const)))
          continuous_const
      have h3 : IsClosed {ζ : ℂ | ζ.im ≤ w.interp (foldStrip ζ.re) - δ / ((m : ℝ) + 2)} :=
        isClosed_le continuous_im
          ((w.continuous_interp.comp (continuous_foldStrip.comp continuous_re)).sub
            continuous_const)
      simpa only [Km, Set.ofPred_and] using h1.inter (h2.inter h3)
    have hsub : Vm m ⊆ Km := fun ζ hζ => ⟨hζ.1.le, hζ.2.1.le, hζ.2.2.le⟩
    refine (closure_minimal hsub hKm_cl).trans fun ζ hζ => ?_
    rw [mem_reflectedStripDomain_iff]
    have hpos : 0 < δ / ((m : ℝ) + 2) := by positivity
    linarith [hζ.2.2]
  have hz_Vm (m : ℕ) : z ∈ Vm m := by
    refine ⟨by simp only [sub_self, zero_re, abs_zero]; positivity,
      by simp only [sub_self, zero_im, abs_zero]; positivity, ?_⟩
    have hlt : δ / ((m : ℝ) + 2) < δ :=
      div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    dsimp [δ] at hlt
    linarith
  have hVm_sub_U (m : ℕ) : Vm m ⊆ U := subset_closure.trans (hVm_cl_sub m)
  let τm : ℕ → Ω → WithTop ℝ≥0 := fun m => firstExitTime X (Vm m)
  have hτm_int (m : ℕ) : ∫ ω, ψ (X ((τm m ω).untopD 0) ω) ∂P = ψ z := by
    have hVmE_open : IsOpen (VmE m) :=
      Complex.complexToEuclidean2.toHomeomorph.isOpen_image.mpr (hVm_open m)
    have hVmE_bdd : Bornology.IsBounded (VmE m) :=
      Complex.complexToEuclidean2.lipschitzWith.isBounded_image (hVm_bdd m)
    have hzE_VmE : zE ∈ VmE m := ⟨z, hz_Vm m, rfl⟩
    have hcl_eq : closure (VmE m) = Complex.complexToEuclidean2 '' closure (Vm m) :=
      (Complex.complexToEuclidean2.toHomeomorph.image_closure (Vm m)).symm
    have hharmE : HarmonicOnNhd (ψ ∘ Complex.complexToEuclidean2.symm) (closure (VmE m)) := by
      rw [hcl_eq, Complex.harmonicOnNhd_comp_complexToEuclidean2_symm_iff]
      exact hψ_harm.mono (hVm_cl_sub m)
    have hτm_eq : τm m = firstExitTime Y (VmE m) := by
      ext1 ω
      simp only [τm, firstExitTime_apply]
      congr 1
      ext t
      have heq : ∀ r : ℝ≥0, X r ω ∉ Vm m ↔ Y r ω ∉ VmE m := fun r => by
        simp only [X, VmE, mem_image]
        constructor
        · intro h ⟨c, hc, hce⟩
          apply h
          have hc' : c = Complex.complexToEuclidean2.symm (Y r ω) := by
            rw [← hce, Complex.complexToEuclidean2.symm_apply_apply]
          rwa [← hc']
        · intro h hc
          exact h ⟨_, hc, Complex.complexToEuclidean2.apply_symm_apply _⟩
      simp_rw [heq]
    have hstop := hW'_ind.integral_stopped_eq_of_harmonicOnNhd_closure hVmE_open hVmE_bdd hzE_VmE
      hharmE
    rw [← hτm_eq] at hstop
    simpa [X, Y, zE] using hstop
  have hXm_mem (m : ℕ) {ω : Ω} (hfin : τ ω < ⊤) :
      X ((τm m ω).untopD 0) ω ∈ closure U := by
    have hfin_m : τm m ω < ⊤ :=
      lt_of_le_of_lt (firstExitTime_mono (hVm_sub_U m) ω) hfin
    exact (frontier_subset_closure.trans (closure_mono (hVm_sub_U m)))
      (mem_frontier_of_firstExitTime_lt_top (hVm_open m) (hX_cont ω)
        (by rw [hX_zero ω]; exact hz_Vm m) hfin_m)
  have htend_ae : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => ψ (X ((τm m ω).untopD 0) ω)) atTop
      (𝓝 (f (Z ω))) := by
    filter_upwards [hτ_fin] with ω hfin
    have hX_fr : X ((τ ω).untopD 0) ω ∈ frontier U :=
      mem_frontier_of_firstExitTime_lt_top hUo (hX_cont ω) (by rw [hX_zero ω]; exact hz) hfin
    have hψ_Z : ψ (X ((τ ω).untopD 0) ω) = f (Z ω) :=
      stripHarmonicPullback_eq_of_mem_frontier φ f hX_fr
    rw [← hψ_Z]
    have ht_time : Tendsto (fun m : ℕ => (τm m ω).untopD 0) atTop (𝓝 ((τ ω).untopD 0)) := by
      rw [tendsto_order]
      refine ⟨fun s hs => ?_, fun s hs => Eventually.of_forall fun m => ?_⟩
      · have hs_lt_τ : (s : WithTop ℝ≥0) < τ ω := by
          cases hτw : τ ω with
          | top => exact WithTop.coe_lt_top s
          | coe t₀ =>
            rw [hτw, WithTop.untopD_coe] at hs
            exact WithTop.coe_lt_coe.mpr hs
        have hIcc_in : ∀ t ∈ Icc (0 : ℝ≥0) s, X t ω ∈ U := fun t ht =>
          mem_of_lt_firstExitTime (lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hs_lt_τ)
        have hne_Icc : (Icc (0 : ℝ≥0) s).Nonempty := ⟨0, left_mem_Icc.mpr bot_le⟩
        have hc_re : ContinuousOn (fun t : ℝ≥0 => |(X t ω - z).re|) (Icc (0 : ℝ≥0) s) :=
          (continuous_abs.comp (continuous_re.comp ((hX_cont ω).sub continuous_const))).continuousOn
        have hc_im : ContinuousOn (fun t : ℝ≥0 => |(X t ω - z).im|) (Icc (0 : ℝ≥0) s) :=
          (continuous_abs.comp (continuous_im.comp ((hX_cont ω).sub continuous_const))).continuousOn
        have hc_gap : ContinuousOn
            (fun t : ℝ≥0 => w.interp (foldStrip (X t ω).re) - (X t ω).im) (Icc (0 : ℝ≥0) s) :=
          ((w.continuous_interp.comp
              (continuous_foldStrip.comp (continuous_re.comp (hX_cont ω)))).sub
            (continuous_im.comp (hX_cont ω))).continuousOn
        obtain ⟨t₁, _, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hc_re
        obtain ⟨t₂, _, ht₂_max⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hc_im
        obtain ⟨t₃, ht₃_mem, ht₃_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc hc_gap
        have hη_pos : 0 < w.interp (foldStrip (X t₃ ω).re) - (X t₃ ω).im :=
          sub_pos.mpr (mem_reflectedStripDomain_iff.mp (hIcc_in t₃ ht₃_mem))
        have h_atTop : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
        have h_div0 : Tendsto (fun m : ℕ => δ / ((m : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        filter_upwards [h_atTop.eventually (Ioi_mem_atTop |(X t₁ ω - z).re|),
          h_atTop.eventually (Ioi_mem_atTop |(X t₂ ω - z).im|),
          h_div0.eventually (Iio_mem_nhds hη_pos)] with m hm1 hm2 hm3
        by_contra hle_s
        push Not at hle_s
        have hle_τm : τm m ω ≤ (s : WithTop ℝ≥0) := by
          cases hτmw : τm m ω with
          | top =>
            exact absurd hτmw (lt_of_le_of_lt (firstExitTime_mono (hVm_sub_U m) ω) hfin).ne
          | coe tm =>
            rw [hτmw, WithTop.untopD_coe] at hle_s
            exact WithTop.coe_le_coe.mpr hle_s
        obtain ⟨u, hu_le, hu_not⟩ :=
          (firstExitTime_le_iff_of_isOpen (hVm_open m) (hX_cont ω) s).mp hle_τm
        have hu_mem : X u ω ∈ Vm m := by
          refine ⟨(ht₁_max ⟨bot_le, hu_le⟩).trans_lt hm1,
            (ht₂_max ⟨bot_le, hu_le⟩).trans_lt hm2, ?_⟩
          have hgap_le : w.interp (foldStrip (X t₃ ω).re) - (X t₃ ω).im ≤
              w.interp (foldStrip (X u ω).re) - (X u ω).im :=
            ht₃_min ⟨bot_le, hu_le⟩
          linarith [show δ / ((m : ℝ) + 2) < w.interp (foldStrip (X t₃ ω).re) - (X t₃ ω).im
            from hm3]
        exact hu_not hu_mem
      · have hle : τm m ω ≤ τ ω := firstExitTime_mono (hVm_sub_U m) ω
        cases hτw : τ ω with
        | top => exact absurd hτw hfin.ne
        | coe t₀ =>
          cases hτmw : τm m ω with
          | top => rw [hτmw, hτw] at hle; exact absurd hle (WithTop.not_top_le_coe t₀)
          | coe tm =>
            rw [hτmw, hτw] at hle
            rw [hτw, WithTop.untopD_coe] at hs
            exact (WithTop.coe_le_coe.mp hle).trans_lt hs
    exact (hψ_cont (X ((τ ω).untopD 0) ω) (frontier_subset_closure hX_fr)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hX_cont ω).continuousAt.tendsto.comp ht_time)
        (Eventually.of_forall fun m => hXm_mem m hfin))
  obtain ⟨C₀, hC₀⟩ := (isCompact_topArc_aux w).exists_bound_of_continuousOn hf
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hψ_bound : ∀ ζ ∈ closure U, |ψ ζ| ≤ C := fun ζ hζ =>
    abs_stripHarmonicPullback_le hφ hf (fun ξ hξ => (hC₀ ξ hξ).trans (le_max_left C₀ 0)) hζ
  let F_seq : ℕ → Ω → ℝ := fun m ω => (closure U).indicator ψ (X ((τm m ω).untopD 0) ω)
  have hψ_ind_meas : Measurable ((closure U).indicator ψ) := by
    classical
    exact ContinuousOn.measurable_piecewise
      hψ_cont continuousOn_const isClosed_closure.measurableSet
  have hF_meas (m : ℕ) : Measurable (F_seq m) := by
    have hst := hX_adp.isStoppingTime_firstExitTime hX_cont (hVm_open m)
    have hmX : Measurable (fun ω => X ((τm m ω).untopD 0) ω) :=
      (measurable_stopped_untopD hX_adp hX_cont hst).mono hst.measurableSpace_le le_rfl
    exact hψ_ind_meas.comp hmX
  have hF_bound (m : ℕ) (ω : Ω) : ‖F_seq m ω‖ ≤ C := by
    by_cases h : X ((τm m ω).untopD 0) ω ∈ closure U
    · simp only [F_seq, Set.indicator_of_mem h]
      exact hψ_bound _ h
    · simp [F_seq, Set.indicator_of_notMem h, hC_nn]
  have hF_ae_eq (m : ℕ) : F_seq m =ᵐ[P] fun ω => ψ (X ((τm m ω).untopD 0) ω) := by
    filter_upwards [hτ_fin] with ω hfin
    exact Set.indicator_of_mem (hXm_mem m hfin) ψ
  have hF_tend_ae : ∀ᵐ ω ∂P, Tendsto (fun m => F_seq m ω) atTop (𝓝 (f (Z ω))) := by
    filter_upwards [htend_ae, hτ_fin] with ω ht hfin
    exact ht.congr fun m => (Set.indicator_of_mem (hXm_mem m hfin) ψ).symm
  have htend_int : Tendsto (fun m => ∫ ω, F_seq m ω ∂P) atTop (𝓝 (∫ ω, f (Z ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun m => (hF_meas m).aestronglyMeasurable) (integrable_const C)
      (fun m => Eventually.of_forall (hF_bound m)) hF_tend_ae
  have hconst_int (m : ℕ) : ∫ ω, F_seq m ω ∂P = ψ z := by
    rw [integral_congr_ae (hF_ae_eq m)]
    exact hτm_int m
  exact tendsto_nhds_unique (htend_int.congr hconst_int) tendsto_const_nhds

/-- For `z ∈ reflectedStripDomain w`, `reflectedStripHarmonicMeasure w z` is a probability
measure. -/
theorem isProbabilityMeasure_reflectedStripHarmonicMeasure (w : BridgeWalk) {z : ℂ}
    (hz : z ∈ reflectedStripDomain w) :
    IsProbabilityMeasure (reflectedStripHarmonicMeasure w z) :=
  (isIndepBrownian_reflected_exit_law (isIndepBrownian_piGluedWienerProcess (Fin 2)) w hz).1

/-- For `z ∈ reflectedStripDomain w`, `reflectedStripHarmonicMeasure w z` is concentrated on
`topArc w`. -/
theorem ae_mem_topArc_reflectedStripHarmonicMeasure (w : BridgeWalk) {z : ℂ}
    (hz : z ∈ reflectedStripDomain w) :
    ∀ᵐ ζ ∂reflectedStripHarmonicMeasure w z, ζ ∈ topArc w :=
  (isIndepBrownian_reflected_exit_law (isIndepBrownian_piGluedWienerProcess (Fin 2)) w hz).2.1

/-- **Reflected harmonic expectation formula**: for `z ∈ reflectedStripDomain w` and `f : ℂ → ℝ`
continuous on `topArc w`, `∫ ζ, f ζ ∂reflectedStripHarmonicMeasure w z` equals the reflected
strip harmonic pullback `stripHarmonicPullback w (canonicalStripMap w) f z`. -/
theorem integral_reflectedStripHarmonicMeasure_eq_stripHarmonicPullback {w : BridgeWalk}
    {f : ℂ → ℝ} (hf : ContinuousOn f (topArc w)) {z : ℂ} (hz : z ∈ reflectedStripDomain w) :
    ∫ ζ, f ζ ∂reflectedStripHarmonicMeasure w z =
      stripHarmonicPullback w (canonicalStripMap w) f z := by
  rw [reflectedStripHarmonicMeasure_def]
  exact
    (isIndepBrownian_reflected_exit_law (isIndepBrownian_piGluedWienerProcess (Fin 2)) w hz).2.2 hf

/-- **Universality of the reflected Brownian exit distribution**: for any two-dimensional
independent Brownian motion `W` under `P` and any `z ∈ reflectedStripDomain w`, the distribution
of `stripReflect (B_{τ̃(Γ)})` started at `z` equals `reflectedStripHarmonicMeasure w z`. -/
theorem IsIndepBrownian.map_stopped_reflectedStrip_eq {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) (w : BridgeWalk) {z : ℂ} (hz : z ∈ reflectedStripDomain w) :
    P.map (fun ω => stripReflect (z + Complex.complexToEuclidean2.symm (planarBM W
      ((firstExitTime (fun t ω' => z + Complex.complexToEuclidean2.symm (planarBM W t ω'))
        (reflectedStripDomain w) ω).untopD 0) ω))) =
      reflectedStripHarmonicMeasure w z := by
  have hlaw := isIndepBrownian_reflected_exit_law hW w hz
  have := hlaw.1
  have := isProbabilityMeasure_reflectedStripHarmonicMeasure w hz
  let μ₁ : FiniteMeasure ℂ :=
    ⟨P.map (fun ω => stripReflect (z + Complex.complexToEuclidean2.symm (planarBM W
      ((firstExitTime (fun t ω' => z + Complex.complexToEuclidean2.symm (planarBM W t ω'))
        (reflectedStripDomain w) ω).untopD 0) ω))), inferInstance⟩
  let μ₂ : FiniteMeasure ℂ := ⟨reflectedStripHarmonicMeasure w z, inferInstance⟩
  suffices hμ : μ₁ = μ₂ from congrArg FiniteMeasure.toMeasure hμ
  refine FiniteMeasure.ext_of_forall_integral_eq fun f => ?_
  change ∫ ζ, f ζ ∂(P.map _) = ∫ ζ, f ζ ∂reflectedStripHarmonicMeasure w z
  rw [hlaw.2.2 f.continuous.continuousOn,
    integral_reflectedStripHarmonicMeasure_eq_stripHarmonicPullback f.continuous.continuousOn hz]

/-! ## Section 3: Theorem `thm:beta` — Weak Convergence to `arcsineEdgeLimitMeasure` -/

/-- For interior points `z ∈ stripDomain w`, integration against
`reflectedStripHarmonicMeasure w z` evaluates directly via `symmetricDiskHarmonic`,
`uhpToSlitDisc`, and `stripInv`. -/
theorem integral_reflectedStripHarmonicMeasure_eq_of_mem_stripDomain {w : BridgeWalk}
    {f : ℂ → ℝ} (hf : ContinuousOn f (topArc w)) {z : ℂ} (hz : z ∈ stripDomain w) :
    ∫ ζ, f ζ ∂reflectedStripHarmonicMeasure w z =
      symmetricDiskHarmonic (canonicalStripMap w) f
        (uhpToSlitDisc (stripInv w (canonicalStripMap w) z)) := by
  classical
  rw [mem_stripDomain_iff] at hz
  have hsr : stripReflect z = z := stripReflect_eq_self_of_mem_Icc ⟨hz.1.le, hz.2.1.le⟩
  have hz_ref : z ∈ reflectedStripDomain w := by
    rw [mem_reflectedStripDomain_iff, foldStrip_eq_of_mem_Icc ⟨hz.1.le, hz.2.1.le⟩]
    exact hz.2.2
  have hnot : stripReflect z ∉ topArc w := by
    rw [hsr, mem_topArc_iff]
    exact fun h => (ne_of_lt hz.2.2) h.2.2
  rw [integral_reflectedStripHarmonicMeasure_eq_stripHarmonicPullback hf hz_ref,
    stripHarmonicPullback_def, ite_eq_right_iff.mpr fun h => absurd h hnot, hsr]

private lemma tendsto_stripInv_cobounded (w : BridgeWalk) :
    Tendsto (stripInv w (canonicalStripMap w))
      (cobounded ℂ ⊓ 𝓟 (stripDomain w)) (cobounded ℂ) := by
  let φ := canonicalStripMap w
  have hφ := isStripConformalMap_canonicalStripMap w
  rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).tendsto_right_iff]
  intro B _
  let K : Set ℂ := φ '' (closedBall (0 : ℂ) (max B 0) ∩ {u : ℂ | 0 ≤ u.im})
  have hK_cpt : IsCompact K := by
    refine IsCompact.image_of_continuousOn ?_
      (hφ.continuousOn.mono inter_subset_right)
    exact Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closedBall.inter (isClosed_le continuous_const continuous_im),
        isBounded_closedBall.subset inter_subset_left⟩
  obtain ⟨R, hKR⟩ := hK_cpt.isBounded.subset_closedBall 0
  rw [eventually_inf_principal]
  have hmem : (closedBall (0 : ℂ) R)ᶜ ∈ cobounded ℂ :=
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem (trivial : R ∈ univ)
  filter_upwards [hmem] with z hzR hzU hinv_mem
  have hz_cl : z ∈ closure (stripDomain w) := subset_closure hzU
  have him : 0 ≤ (stripInv w φ z).im := stripInv_im_nonneg hφ hz_cl
  have hφ_eq : φ (stripInv w φ z) = z := apply_stripInv_of_mem hφ hz_cl
  have hle_max : stripInv w φ z ∈ closedBall (0 : ℂ) (max B 0) :=
    closedBall_subset_closedBall (le_max_left B 0) hinv_mem
  have hzK : z ∈ K := ⟨stripInv w φ z, ⟨hle_max, him⟩, hφ_eq⟩
  exact hzR (hKR hzK)

/-- **Theorem `thm:beta` (continuous-test formulation)**: for any `f : ℂ → ℝ` continuous on
`topArc w`, `∫ ζ, f ζ ∂reflectedStripHarmonicMeasure w z` converges to
`∫ ζ, f ζ ∂arcsineEdgeLimitMeasure w` as `|z| → ∞` within `stripDomain w`. -/
theorem tendsto_integral_reflectedStripHarmonicMeasure_cobounded {w : BridgeWalk}
    {f : ℂ → ℝ} (hf : ContinuousOn f (topArc w)) :
    Tendsto (fun z => ∫ ζ, f ζ ∂reflectedStripHarmonicMeasure w z)
      (cobounded ℂ ⊓ 𝓟 (stripDomain w))
      (𝓝 (∫ ζ, f ζ ∂arcsineEdgeLimitMeasure w)) := by
  let φ := canonicalStripMap w
  have hφ := isStripConformalMap_canonicalStripMap w
  have h_uhp : Tendsto (fun z => uhpToSlitDisc (stripInv w φ z))
      (cobounded ℂ ⊓ 𝓟 (stripDomain w)) (𝓝[closedBall (0 : ℂ) 1] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_uhpToSlitDisc_cobounded.comp (tendsto_stripInv_cobounded w))
      (Eventually.of_forall fun z => uhpToSlitDisc_mem_closedBall _)
  have h_disk : Tendsto
      (fun z => symmetricDiskHarmonic φ f (uhpToSlitDisc (stripInv w φ z)))
      (cobounded ℂ ⊓ 𝓟 (stripDomain w))
      (𝓝 (∫ ζ, f ζ ∂arcsineEdgeLimitMeasure w)) := by
    rw [← symmetricDiskHarmonic_zero_eq_integral_arcsineEdgeLimitMeasure hφ hf]
    have h0_cont := (continuousOn_symmetricDiskHarmonic hφ hf 0 (mem_closedBall_self zero_le_one))
    exact h0_cont.tendsto.comp h_uhp
  refine h_disk.congr' (eventually_inf_principal.mpr (Eventually.of_forall fun z hz => ?_))
  exact (integral_reflectedStripHarmonicMeasure_eq_of_mem_stripDomain hf hz).symm

/-- **Theorem `thm:beta` (weak convergence on `BoundedContinuousFunction ℂ ℝ`)**:
`reflectedStripHarmonicMeasure w z` converges weakly to `arcsineEdgeLimitMeasure w` as
`|z| → ∞` within `stripDomain w`. -/
theorem tendsto_integral_reflectedStripHarmonicMeasure_bcf (w : BridgeWalk)
    (f : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun z => ∫ ζ, f ζ ∂reflectedStripHarmonicMeasure w z)
      (cobounded ℂ ⊓ 𝓟 (stripDomain w))
      (𝓝 (∫ ζ, f ζ ∂arcsineEdgeLimitMeasure w)) :=
  tendsto_integral_reflectedStripHarmonicMeasure_cobounded f.continuous.continuousOn

/-- **Vertical deep-strip limit**: for every `x ∈ (0, 1)` and continuous boundary function
`f : topArc w → ℝ`, `∫ ζ, f ζ ∂reflectedStripHarmonicMeasure w (x + i y)` converges to
`∫ ζ, f ζ ∂arcsineEdgeLimitMeasure w` as `y → -∞`. -/
theorem tendsto_integral_reflectedStripHarmonicMeasure_vertical {w : BridgeWalk}
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {f : ℂ → ℝ} (hf : ContinuousOn f (topArc w)) :
    Tendsto (fun y : ℝ => ∫ ζ, f ζ ∂reflectedStripHarmonicMeasure w ((x : ℂ) + (y : ℂ) * Complex.I))
      atBot (𝓝 (∫ ζ, f ζ ∂arcsineEdgeLimitMeasure w)) := by
  have h_ray : Tendsto (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) atBot
      (cobounded ℂ ⊓ 𝓟 (stripDomain w)) := by
    refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
    · rw [← tendsto_norm_atTop_iff_cobounded]
      have hge : ∀ᶠ y : ℝ in atBot, -y ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
        have him := Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)
        simp only [add_im, ofReal_im, mul_im, ofReal_re, Complex.I_im, mul_one,
          Complex.I_re, mul_zero, add_zero, zero_add] at him
        rwa [abs_of_neg hy] at him
      exact tendsto_atTop_mono' atBot hge tendsto_neg_atBot_atTop
    · filter_upwards [eventually_lt_atBot (w.interp x)] with y hy
      rw [mem_stripDomain_iff]
      simp only [add_re, ofReal_re, mul_re, Complex.I_re, mul_zero, ofReal_im, Complex.I_im,
        mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
      exact ⟨hx.1, hx.2, hy⟩
  exact (tendsto_integral_reflectedStripHarmonicMeasure_cobounded hf).comp h_ray

/-! ## Section 4: Mixed Dirichlet–Neumann BVP and Bisection Strategies 1 and 2 -/

/-- Harmonicity of `ψ(z) = ∫ ζ, f ζ ∂reflectedStripHarmonicMeasure w z` on
`reflectedStripDomain w` (and in particular on `stripDomain w`). -/
theorem harmonicOnNhd_integral_reflectedStripHarmonicMeasure {w : BridgeWalk}
    {f : ℂ → ℝ} (hf : ContinuousOn f (topArc w)) :
    HarmonicOnNhd (fun z => ∫ ζ, f ζ ∂reflectedStripHarmonicMeasure w z)
      (reflectedStripDomain w) := by
  have hharm := harmonicOnNhd_stripHarmonicPullback (isStripConformalMap_canonicalStripMap w) hf
  intro z hz
  have hev : (fun ζ => ∫ ξ, f ξ ∂reflectedStripHarmonicMeasure w ζ) =ᶠ[𝓝 z]
      stripHarmonicPullback w (canonicalStripMap w) f := by
    filter_upwards [(isOpen_reflectedStripDomain w).mem_nhds hz] with ζ hζ
    exact integral_reflectedStripHarmonicMeasure_eq_stripHarmonicPullback hf hζ
  exact (harmonicAt_congr_nhds hev).mpr (hharm z hz)

/-- Dirichlet boundary attainment along `topArc w`: `∫ ξ, f ξ ∂reflectedStripHarmonicMeasure w z`
tends to `f ζ` as `z → ζ` within `reflectedStripDomain w`. -/
theorem tendsto_integral_reflectedStripHarmonicMeasure_topArc {w : BridgeWalk}
    {f : ℂ → ℝ} (hf : ContinuousOn f (topArc w)) {ζ : ℂ} (hζ : ζ ∈ topArc w) :
    Tendsto (fun z => ∫ ξ, f ξ ∂reflectedStripHarmonicMeasure w z)
      (𝓝[reflectedStripDomain w] ζ) (𝓝 (f ζ)) := by
  rw [mem_topArc_iff] at hζ
  have hφ := isStripConformalMap_canonicalStripMap w
  have hζ_fr : ζ ∈ frontier (reflectedStripDomain w) := by
    rw [frontier_reflectedStripDomain]
    have hre : foldStrip ζ.re = ζ.re := foldStrip_eq_of_mem_Icc ⟨hζ.1, hζ.2.1⟩
    simp [hre, hζ.2.2]
  have hsr : stripReflect ζ = ζ := stripReflect_eq_self_of_mem_Icc ⟨hζ.1, hζ.2.1⟩
  have hval : stripHarmonicPullback w (canonicalStripMap w) f ζ = f ζ := by
    rw [stripHarmonicPullback_eq_of_mem_frontier _ f hζ_fr, hsr]
  have hcont := continuousOn_stripHarmonicPullback hφ hf ζ (frontier_subset_closure hζ_fr)
  rw [ContinuousWithinAt, hval] at hcont
  have htend := hcont.mono_left (nhdsWithin_mono ζ subset_closure)
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (integral_reflectedStripHarmonicMeasure_eq_stripHarmonicPullback hf hz).symm

/-- Homogeneous Neumann boundary condition along the left wall `{i y : y < 0}`: the horizontal
partial derivative vanishes at `x = 0`. -/
theorem deriv_integral_reflectedStripHarmonicMeasure_leftWall {w : BridgeWalk}
    {f : ℂ → ℝ} (hf : ContinuousOn f (topArc w)) {y : ℝ} (hy : y < 0) :
    deriv (fun x : ℝ => ∫ ζ, f ζ ∂reflectedStripHarmonicMeasure w
      ((x : ℂ) + (y : ℂ) * Complex.I)) 0 = 0 := by
  let φ := canonicalStripMap w
  have hφ := isStripConformalMap_canonicalStripMap w
  let ψ : ℂ → ℝ := stripHarmonicPullback w φ f
  let g : ℝ → ℝ := fun x => ψ ((x : ℂ) + (y : ℂ) * Complex.I)
  have h0_mem : ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ reflectedStripDomain w := by
    rw [mem_reflectedStripDomain_iff]
    simp only [ofReal_zero, zero_add, mul_re, ofReal_re, Complex.I_re, mul_zero,
      ofReal_im, Complex.I_im, mul_one, sub_self, foldStrip_eq_of_mem_Icc (left_mem_Icc.mpr
      zero_le_one), w.interp_zero, mul_im, add_zero]
    exact hy
  have hg_diff : DifferentiableAt ℝ g 0 := by
    have hψ_diff : DifferentiableAt ℝ ψ (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
      (harmonicOnNhd_stripHarmonicPullback hφ hf _ h0_mem).1.differentiableAt two_ne_zero
    have hcurve : DifferentiableAt ℝ (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) 0 := by
      fun_prop
    exact hψ_diff.comp 0 hcurve
  have hg_even : ∀ x : ℝ, g (-x) = g x := fun x => by
    have hconj : -conj ((x : ℂ) + (y : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    dsimp only [g, ψ]
    rw [← hconj, stripHarmonicPullback_neg_re]
  have hdg0 : deriv g 0 = 0 := by
    have hd1 : HasDerivAt g (deriv g 0) (Neg.neg (0 : ℝ)) := by
      simpa using hg_diff.hasDerivAt
    have hd2 : HasDerivAt (g ∘ Neg.neg) (deriv g 0 * (-1)) 0 :=
      hd1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have hfun_eq : (g ∘ Neg.neg) = g := funext hg_even
    rw [hfun_eq] at hd2
    linarith [hg_diff.hasDerivAt.unique hd2]
  have hev : (fun x : ℝ => ∫ ζ, f ζ ∂reflectedStripHarmonicMeasure w
      ((x : ℂ) + (y : ℂ) * Complex.I)) =ᶠ[𝓝 (0 : ℝ)] g := by
    have hcont_curve : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
    filter_upwards [hcont_curve.continuousAt.preimage_mem_nhds
      ((isOpen_reflectedStripDomain w).mem_nhds h0_mem)] with x hx
    exact integral_reflectedStripHarmonicMeasure_eq_stripHarmonicPullback hf hx
  rw [hev.deriv_eq, hdg0]

/-- Homogeneous Neumann boundary condition along the right wall `{1 + i y : y < 0}`: the horizontal
partial derivative vanishes at `x = 1`. -/
theorem deriv_integral_reflectedStripHarmonicMeasure_rightWall {w : BridgeWalk}
    {f : ℂ → ℝ} (hf : ContinuousOn f (topArc w)) {y : ℝ} (hy : y < 0) :
    deriv (fun x : ℝ => ∫ ζ, f ζ ∂reflectedStripHarmonicMeasure w
      ((x : ℂ) + (y : ℂ) * Complex.I)) 1 = 0 := by
  let φ := canonicalStripMap w
  have hφ := isStripConformalMap_canonicalStripMap w
  let ψ : ℂ → ℝ := stripHarmonicPullback w φ f
  let g : ℝ → ℝ := fun x => ψ ((x : ℂ) + (y : ℂ) * Complex.I)
  have h1_mem : ((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ reflectedStripDomain w := by
    rw [mem_reflectedStripDomain_iff]
    simp only [ofReal_one, add_re, one_re, mul_re, ofReal_re, Complex.I_re, mul_zero,
      ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      foldStrip_eq_of_mem_Icc (right_mem_Icc.mpr zero_le_one), w.interp_one, add_im,
      one_im, mul_im, zero_add]
    exact hy
  have hg_diff : DifferentiableAt ℝ g 1 := by
    have hψ_diff : DifferentiableAt ℝ ψ (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
      (harmonicOnNhd_stripHarmonicPullback hφ hf _ h1_mem).1.differentiableAt two_ne_zero
    have hcurve : DifferentiableAt ℝ (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) 1 := by
      fun_prop
    exact hψ_diff.comp 1 hcurve
  have hg_symm : ∀ h : ℝ, g (1 - h) = g (1 + h) := fun h => by
    have hconj : 2 - conj (((1 + h : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        ((1 - h : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp; ring
    dsimp only [g, ψ]
    rw [← hconj, stripHarmonicPullback_two_sub_re]
  have hdg1 : deriv g 1 = 0 := by
    have hd_at1 : HasDerivAt g (deriv g 1) 1 := hg_diff.hasDerivAt
    have hd_plus : HasDerivAt (g ∘ fun h : ℝ => 1 + h) (deriv g 1 * 1) 0 := by
      have h1 : HasDerivAt (fun h : ℝ => 1 + h) 1 (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).const_add 1
      have h1' : HasDerivAt g (deriv g 1) ((fun h : ℝ => 1 + h) 0) := by simpa using hd_at1
      exact h1'.comp (0 : ℝ) h1
    have hd_minus : HasDerivAt (g ∘ fun h : ℝ => 1 - h) (deriv g 1 * (-1)) 0 := by
      have h2 : HasDerivAt (fun h : ℝ => 1 - h) (-1) (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).const_sub 1
      have h2' : HasDerivAt g (deriv g 1) ((fun h : ℝ => 1 - h) 0) := by simpa using hd_at1
      exact h2'.comp (0 : ℝ) h2
    have hfun_eq : (g ∘ fun h : ℝ => 1 - h) = g ∘ fun h : ℝ => 1 + h := funext hg_symm
    rw [hfun_eq] at hd_minus
    linarith [hd_plus.unique hd_minus]
  have hev : (fun x : ℝ => ∫ ζ, f ζ ∂reflectedStripHarmonicMeasure w
      ((x : ℂ) + (y : ℂ) * Complex.I)) =ᶠ[𝓝 (1 : ℝ)] g := by
    have hcont_curve : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
    filter_upwards [hcont_curve.continuousAt.preimage_mem_nhds
      ((isOpen_reflectedStripDomain w).mem_nhds h1_mem)] with x hx
    exact integral_reflectedStripHarmonicMeasure_eq_stripHarmonicPullback hf hx
  rw [hev.deriv_eq, hdg1]

/-- The `k`-th piecewise linear edge `E_k` of the bridge walk graph `topArc w`, connecting
`t_k + i W_k` to `t_{k+1} + i W_{k+1}`. -/
def walkEdge (w : BridgeWalk) (k : Fin w.n) : Set ℂ :=
  {z : ℂ | w.t k.castSucc ≤ z.re ∧ z.re ≤ w.t k.succ ∧ z.im = w.interp z.re}

theorem walkEdge_def (w : BridgeWalk) (k : Fin w.n) :
    walkEdge w k = {z : ℂ | w.t k.castSucc ≤ z.re ∧ z.re ≤ w.t k.succ ∧ z.im = w.interp z.re} :=
  by rfl

@[simp]
theorem mem_walkEdge_iff {w : BridgeWalk} {k : Fin w.n} {z : ℂ} :
    z ∈ walkEdge w k ↔ w.t k.castSucc ≤ z.re ∧ z.re ≤ w.t k.succ ∧ z.im = w.interp z.re :=
  Iff.rfl

theorem walkEdge_subset_topArc (w : BridgeWalk) (k : Fin w.n) :
    walkEdge w k ⊆ topArc w := fun _ hz => by
  rw [mem_topArc_iff]
  exact ⟨(w.t_nonneg k.castSucc).trans hz.1, hz.2.1.trans (w.t_le_one k.succ), hz.2.2⟩

private lemma isClosed_walkEdge (w : BridgeWalk) (k : Fin w.n) : IsClosed (walkEdge w k) := by
  have hset : walkEdge w k =
      {z : ℂ | w.t k.castSucc ≤ z.re} ∩
        ({z : ℂ | z.re ≤ w.t k.succ} ∩ {z : ℂ | z.im = w.interp z.re}) := by
    ext z; simp [mem_walkEdge_iff]
  rw [hset]
  exact (isClosed_le continuous_const continuous_re).inter
    ((isClosed_le continuous_re continuous_const).inter
      (isClosed_eq continuous_im (w.continuous_interp.comp continuous_re)))

/-- The `n` edges `walkEdge w k` cover `topArc w`. -/
theorem iUnion_walkEdge_eq_topArc (w : BridgeWalk) :
    (⋃ k : Fin w.n, walkEdge w k) = topArc w := by
  refine Subset.antisymm (iUnion_subset (walkEdge_subset_topArc w)) ?_
  intro z hz
  rw [mem_topArc_iff] at hz
  rw [mem_iUnion]
  let S : Finset (Fin (w.n + 1)) := Finset.univ.filter fun j => z.re ≤ w.t j
  have hS_ne : S.Nonempty := ⟨⟨w.n, Nat.lt_succ_self w.n⟩, by simp [S, w.htn, hz.2.1]⟩
  let j₀ : Fin (w.n + 1) := S.min' hS_ne
  have hj₀_mem : z.re ≤ w.t j₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  rcases Fin.eq_zero_or_eq_succ j₀ with hj0 | ⟨k, hjk⟩
  · have hle0 : z.re ≤ 0 := by simpa [hj0, w.ht0] using hj₀_mem
    refine ⟨⟨0, w.hn⟩, ?_, ?_, hz.2.2⟩
    · simp [w.ht0, hz.1]
    · have h0_le : w.t (0 : Fin (w.n + 1)) ≤ w.t (⟨0, w.hn⟩ : Fin w.n).succ :=
        w.ht.monotone (Fin.zero_le _)
      rw [w.ht0] at h0_le
      linarith
  · refine ⟨k, ?_, ?_, hz.2.2⟩
    · by_contra! hlt
      have hcast_in : k.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩
      have hmin_le : j₀ ≤ k.castSucc := Finset.min'_le S k.castSucc hcast_in
      rw [hjk] at hmin_le
      exact absurd hmin_le (not_le.mpr Fin.castSucc_lt_succ)
    · simpa [hjk] using hj₀_mem

/-- Edge-limit harmonic measure weight `ω̃(E_k, Γ, ∞)` assigned to the `k`-th edge of `w`. -/
noncomputable def edgeHarmonicWeight (w : BridgeWalk) (k : Fin w.n) : ℝ :=
  (arcsineEdgeLimitMeasure w).real (walkEdge w k)

theorem edgeHarmonicWeight_def (w : BridgeWalk) (k : Fin w.n) :
    edgeHarmonicWeight w k = (arcsineEdgeLimitMeasure w).real (walkEdge w k) := by rfl

theorem edgeHarmonicWeight_nonneg (w : BridgeWalk) (k : Fin w.n) :
    0 ≤ edgeHarmonicWeight w k :=
  ENNReal.toReal_nonneg

private lemma arcsineEdgeLimitMeasure_singleton (w : BridgeWalk) (ζ : ℂ) :
    arcsineEdgeLimitMeasure w {ζ} = 0 := by
  have hφ := isStripConformalMap_canonicalStripMap w
  have hc : Continuous (fun x : ℝ => canonicalStripMap w (x : ℂ)) :=
    hφ.continuousOn.comp_continuous continuous_ofReal fun _ => by simp
  let μ : Measure ℝ := volume.withDensity (fun x : ℝ => ENNReal.ofReal (arcsineDensity x))
  have hsplit : {x : ℝ | canonicalStripMap w (x : ℂ) = ζ} ⊆
      ({x : ℝ | canonicalStripMap w (x : ℂ) = ζ} ∩ Icc (0 : ℝ) 1) ∪ (Ioo (0 : ℝ) 1)ᶜ := by
    intro x hx
    by_cases hIoo : x ∈ Ioo (0 : ℝ) 1
    · exact Or.inl ⟨hx, Ioo_subset_Icc_self hIoo⟩
    · exact Or.inr hIoo
  have hpart1 : μ ({x : ℝ | canonicalStripMap w (x : ℂ) = ζ} ∩ Icc (0 : ℝ) 1) = 0 := by
    have hsub : ({x : ℝ | canonicalStripMap w (x : ℂ) = ζ} ∩ Icc (0 : ℝ) 1 : Set ℝ).Subsingleton :=
      fun _ ha _ hb => hφ.bijOn_topArc.injOn ha.2 hb.2 (ha.1.trans hb.1.symm)
    have hvol0 : volume ({x : ℝ | canonicalStripMap w (x : ℂ) = ζ} ∩ Icc (0 : ℝ) 1) = 0 :=
      hsub.measure_zero volume
    have hmeas_eq : MeasurableSet {x : ℝ | canonicalStripMap w (x : ℂ) = ζ} :=
      hc.measurable (measurableSet_singleton ζ)
    have hmeas1 : MeasurableSet ({x : ℝ | canonicalStripMap w (x : ℂ) = ζ} ∩ Icc (0 : ℝ) 1) :=
      MeasurableSet.inter hmeas_eq measurableSet_Icc
    rw [withDensity_apply _ hmeas1, setLIntegral_measure_zero _ _ hvol0]
  have hpart2 : μ (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Ioo.compl]
    have hzero_compl : ∀ x ∈ (Ioo (0 : ℝ) 1)ᶜ, ENNReal.ofReal (arcsineDensity x) = 0 := by
      intro x hx
      rw [arcsineDensity_def, ite_eq_right_iff.mpr fun h => absurd h hx, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo.compl fun x hx => hzero_compl x hx,
      lintegral_zero]
  rw [arcsineEdgeLimitMeasure_def, Measure.map_apply hc.measurable (measurableSet_singleton ζ)]
  exact le_antisymm ((measure_mono hsplit).trans ((measure_union_le _ _).trans (by
    rw [hpart1, hpart2, add_zero]))) bot_le

/-- The edge-limit harmonic weights of the `n` edges of a bridge walk sum to `1`. -/
theorem sum_edgeHarmonicWeight_eq_one (w : BridgeWalk) :
    ∑ k : Fin w.n, edgeHarmonicWeight w k = 1 := by
  have := isProbabilityMeasure_arcsineEdgeLimitMeasure w
  have h_ae_disj : Set.Pairwise (↑(Finset.univ : Finset (Fin w.n)) : Set (Fin w.n))
      (Function.onFun (AEDisjoint (arcsineEdgeLimitMeasure w)) (walkEdge w)) := by
    intro j _ k _ hjk
    change arcsineEdgeLimitMeasure w (walkEdge w j ∩ walkEdge w k) = 0
    let P2 : Set ℂ := {(w.t j.succ : ℂ) + (w.W j.succ : ℂ) * Complex.I,
      (w.t k.succ : ℂ) + (w.W k.succ : ℂ) * Complex.I}
    have hinter_sub : walkEdge w j ∩ walkEdge w k ⊆ P2 := by
      intro z hz
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hle : j.succ ≤ k.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hlt
        have hre : z.re = w.t j.succ := le_antisymm hz.1.2.1 (hz.2.1.trans' (w.ht.monotone hle))
        left
        apply Complex.ext
        · simpa using hre
        · simp [hz.1.2.2, hre]
      · have hle : k.succ ≤ j.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hgt
        have hre : z.re = w.t k.succ := le_antisymm hz.2.2.1 (hz.1.1.trans' (w.ht.monotone hle))
        right
        apply Complex.ext
        · simpa using hre
        · simp [hz.2.2.2, hre]
    have hP2_zero : arcsineEdgeLimitMeasure w P2 = 0 := by
      rw [show P2 = {(w.t j.succ : ℂ) + (w.W j.succ : ℂ) * Complex.I} ∪
        {(w.t k.succ : ℂ) + (w.W k.succ : ℂ) * Complex.I} by ext; simp [P2, or_comm]]
      exact le_antisymm ((measure_union_le _ _).trans (by
        rw [arcsineEdgeLimitMeasure_singleton, arcsineEdgeLimitMeasure_singleton, add_zero]))
        bot_le
    exact le_antisymm ((measure_mono hinter_sub).trans hP2_zero.le) bot_le
  have hsum_meas : arcsineEdgeLimitMeasure w (⋃ k ∈ (Finset.univ : Finset (Fin w.n)),
      walkEdge w k) = ∑ k : Fin w.n, arcsineEdgeLimitMeasure w (walkEdge w k) :=
    measure_biUnion_finset₀ h_ae_disj fun k _ =>
      (isClosed_walkEdge w k).measurableSet.nullMeasurableSet
  have hunion : (⋃ k ∈ (Finset.univ : Finset (Fin w.n)), walkEdge w k) = topArc w := by
    simpa only [Finset.mem_univ, iUnion_true] using iUnion_walkEdge_eq_topArc w
  have htop_one : arcsineEdgeLimitMeasure w (topArc w) = 1 := by
    have hcompl : arcsineEdgeLimitMeasure w (topArc w)ᶜ = 0 :=
      ae_iff.mp (ae_mem_topArc_arcsineEdgeLimitMeasure w)
    have hadd := measure_add_measure_compl (isClosed_topArc_aux w).measurableSet
      (μ := arcsineEdgeLimitMeasure w)
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  rw [hunion, htop_one] at hsum_meas
  have htoReal := congrArg ENNReal.toReal hsum_meas
  rw [ENNReal.toReal_one, ENNReal.toReal_sum fun k _ => measure_ne_top _ _] at htoReal
  exact htoReal.symm

/-- **Bisection Strategy 1** (deterministic maximum-weight edge choice): selects an edge index
`k : Fin w.n` maximizing the edge-limit harmonic measure `edgeHarmonicWeight w k`. -/
noncomputable def bisectionStrategy1 (w : BridgeWalk) : Fin w.n :=
  Classical.choose (Finset.exists_max_image Finset.univ (edgeHarmonicWeight w)
    ⟨⟨0, w.hn⟩, Finset.mem_univ _⟩)

theorem bisectionStrategy1_def (w : BridgeWalk) :
    bisectionStrategy1 w =
      Classical.choose (Finset.exists_max_image Finset.univ (edgeHarmonicWeight w)
        ⟨⟨0, w.hn⟩, Finset.mem_univ _⟩) := by rfl

/-- Strategy 1 achieves the maximum edge-limit harmonic weight among all edges of `w`. -/
theorem le_edgeHarmonicWeight_bisectionStrategy1 (w : BridgeWalk) (k : Fin w.n) :
    edgeHarmonicWeight w k ≤ edgeHarmonicWeight w (bisectionStrategy1 w) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ (edgeHarmonicWeight w)
    ⟨⟨0, w.hn⟩, Finset.mem_univ _⟩)).2 k (Finset.mem_univ k)

/-- **Bisection Strategy 2** (Monte Carlo edge sampling distribution): the probability measure
on edge indices `Fin w.n` assigning probability `edgeHarmonicWeight w k` to edge `k`. -/
noncomputable def bisectionStrategy2 (w : BridgeWalk) : Measure (Fin w.n) :=
  Measure.sum fun k : Fin w.n => ENNReal.ofReal (edgeHarmonicWeight w k) • Measure.dirac k

theorem bisectionStrategy2_def (w : BridgeWalk) :
    bisectionStrategy2 w =
      Measure.sum fun k : Fin w.n => ENNReal.ofReal (edgeHarmonicWeight w k) • Measure.dirac k :=
  by rfl

/-- Under Strategy 2, the probability of selecting edge `k` equals `edgeHarmonicWeight w k`. -/
@[simp]
theorem bisectionStrategy2_real_singleton (w : BridgeWalk) (k : Fin w.n) :
    (bisectionStrategy2 w).real {k} = edgeHarmonicWeight w k := by
  rw [Measure.real, bisectionStrategy2_def, Measure.sum_apply _ (measurableSet_singleton k),
    tsum_eq_single k]
  · simp [ENNReal.toReal_ofReal (edgeHarmonicWeight_nonneg w k)]
  · intro j hjk
    simp [hjk.symm]

/-- Strategy 2 defines a probability distribution on the edge indices `Fin w.n`. -/
theorem isProbabilityMeasure_bisectionStrategy2 (w : BridgeWalk) :
    IsProbabilityMeasure (bisectionStrategy2 w) := by
  refine ⟨?_⟩
  rw [bisectionStrategy2_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => edgeHarmonicWeight_nonneg w k),
    sum_edgeHarmonicWeight_eq_one w, ENNReal.ofReal_one]

/-- Vertical inverse-temperature rescaling `β w` (`β ∈ [0, ∞)`), scaling the walk heights `W_k`
by `β` while preserving the partition times `t_k`. -/
def BridgeWalk.scale (w : BridgeWalk) (β : ℝ) : BridgeWalk where
  n := w.n
  hn := w.hn
  t := w.t
  ht := w.ht
  ht0 := w.ht0
  htn := w.htn
  W := fun k => β * w.W k
  hW0 := by simp [w.hW0]
  hWn := by simp [w.hWn]

@[simp]
theorem BridgeWalk.scale_interp (w : BridgeWalk) (β s : ℝ) :
    (w.scale β).interp s = β * w.interp s := by
  rw [BridgeWalk.interp_def, BridgeWalk.interp_def]
  change ∑ k : Fin w.n,
      (if w.t k.castSucc < s ∧ s ≤ w.t k.succ then
        (w.t k.succ - s) / (w.t k.succ - w.t k.castSucc) * (β * w.W k.castSucc) +
          (s - w.t k.castSucc) / (w.t k.succ - w.t k.castSucc) * (β * w.W k.succ)
      else 0) =
    β * ∑ k : Fin w.n,
      (if w.t k.castSucc < s ∧ s ≤ w.t k.succ then
        (w.t k.succ - s) / (w.t k.succ - w.t k.castSucc) * w.W k.castSucc +
          (s - w.t k.castSucc) / (w.t k.succ - w.t k.castSucc) * w.W k.succ
      else 0)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

end Papers.arxiv_2312_17705
