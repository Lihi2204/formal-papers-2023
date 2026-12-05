module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxiong Chen, Lingwei Ma, "Gibbons'
   conjecture for entire solutions of master equations", arXiv:2304.07888,
   https://arxiv.org/abs/2304.07888, DOI: https://doi.org/10.1142/s0219199724500305. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FractionalHeatOperator
public import PaperLib.Analysis.PDE.MasterTemporalRegularity
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Papers.arxiv_2304_07888.CutoffBounds
public import Papers.arxiv_2304_07888.Defs
public import Papers.arxiv_2304_07888.ExteriorDensity
public import Papers.arxiv_2304_07888.UnboundedMaximumPrinciple

import PaperLib.Analysis.PDE.FractionalHeatKernel
import PaperLib.Analysis.PDE.ParabolicHolderBounds
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Directional and Vertical Sliding Monotonicity for Entire Master Equations

This module formalizes Steps 1 and 2 of the direct sliding method in Section 4 of
`arXiv:2304.07888` (`\label{Mainresult}`, `main.tex:1024-1378`) under standard Lean axioms,
establishing directional strict monotonicity `u(x, t) < u(x + λ ν, t)` along every direction `ν`
with `ν_n > 0` (and in particular along the vertical axis `e_n`).

* **Step 1 (`slideDiff_nonpos_of_large`)**: using `TendstoUniformlyLastCoord u`,
  `IsTailNonincreasing f δ`, and the unbounded-domain maximum principle on `{x | x_n < M}`, we
  obtain `a > 0` such that `w_{λ, ν}(x, t) ≤ 0` everywhere on `ℝ^n × ℝ` for all
  `λ ≥ 2a / ν_n`.
* **Step 2 (`slideDiff_nonpos`, `slideDiff_neg`)**: under the global uniform-in-`t` boundedness and
  equicontinuity hypotheses on `f(t, ·)` on `[-1, 1]` (repaired as documented in
  `README.md#formalization-notes` and
  `AsymptoticWitnesses.lean`), the infimal sliding threshold `λ_0` equals `0`, yielding
  `w_{λ, ν} ≤ 0` for all `λ ≥ 0` and strict inequality `w_{λ, ν} < 0` for all `λ > 0` via the
  strong past maximum principle (`FractionalHeat.eq_on_past_of_masterOperator_eq_zero`).

To handle every spatial dimension `n ≥ 1` uniformly without the `(B_R(0) \ B_r(0))` `|x'| > r`
hole occurring when `n = 1` in `main.tex:1229-1239`, the compactness contradiction for
`sup_{|x_n| ≤ a} w_{λ_0} < 0` restricts the nonnegative symmetric integral representation of
`masterOperator s wbar_k (0, 0)` directly to the interior cylinder
`K_2 = closedBall 0 R × [-R^2, -2]`, where the localized bump `η_k` vanishes identically because
`τ ≤ -2` (`τ + tbar_k < t_k - 1`).

## Main declarations

* `Papers.«arxiv-2304.07888».slideDiff_nonpos_of_large`: Section 4 Step 1 initial sliding bound for
  large `λ` along any direction `ν` with `0 < lastCoord ν`.
* `Papers.«arxiv-2304.07888».slideDiff_nonpos`: Section 4 Step 2 weak sliding monotonicity
  `u(x, t) ≤ u(x + λ ν, t)` for all `λ ≥ 0` and `0 < lastCoord ν`.
* `Papers.«arxiv-2304.07888».slideDiff_neg`: Section 4 Step 2 strict directional sliding
  monotonicity `u(x, t) < u(x + λ ν, t)` for all `λ > 0` and `0 < lastCoord ν`.
* `Papers.«arxiv-2304.07888».vertSlideDiff_neg`,
  `Papers.«arxiv-2304.07888».strictMono_lastCoord_of_masterEquation`: vertical specialization
  along `e_n` and strict monotonicity of `x_n ↦ u(x', x_n, t)`.

## Source correspondence

* Section 4 Step 1 (`\eqref{Main1}`–`\eqref{Main5}`): `main.tex:1024-1095`.
* Section 4 Step 2 (`\eqref{Main6}`–`\eqref{Main21}`): `main.tex:1097-1367`.
* Directional step (`0 < ν_n`): `main.tex:1371-1374`.

## Formalization notes

* See `README.md#formalization-notes` for the uniform-in-`t` boundedness and equicontinuity
  repair of Theorem 1.1 / Step 2 and the `n = 1` hole in `main.tex:1229-1239`.
-/

public section

namespace Papers.arxiv_2304_07888

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction Topology

noncomputable section

/-! ### 1. Auxiliary Compactness, Kernel Continuity, and Integral Helpers -/

private lemma exists_subseq_tendstoUniformlyOn_of_compact
    {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K)
    {f : ℕ → X → ℝ} (hf_cont : ∀ k, Continuous (f k))
    {M : ℝ} (_hM : 0 ≤ M) (hf_bdd : ∀ k x, |f k x| ≤ M)
    (hf_eq : Equicontinuous f) :
    ∃ (φ : ℕ → ℕ) (g : X → ℝ), StrictMono φ ∧ ContinuousOn g K ∧
      TendstoUniformlyOn (fun j ↦ f (φ j)) g atTop K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let seq : ℕ → BoundedContinuousFunction K ℝ := fun k ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K ↦ f k x.1, (hf_cont k).comp continuous_subtype_val⟩
  let A : Set (BoundedContinuousFunction K ℝ) := Set.range seq
  have h_in_s : ∀ (g : BoundedContinuousFunction K ℝ) (x : K),
      g ∈ A → g x ∈ Set.Icc (-M) M := by
    rintro _ x ⟨k, rfl⟩
    exact abs_le.mp (hf_bdd k x.1)
  have hK_eq : Equicontinuous (fun k (x : K) ↦ f k x.1) := fun x U hU ↦ by
    rw [nhds_subtype]
    exact Filter.Eventually.comap (hf_eq x.1 U hU) (Subtype.val : K → X)
  let k_of : A → ℕ := fun g ↦ Classical.choose g.2
  have hk_of : ∀ g : A, seq (k_of g) = g.1 := fun g ↦ Classical.choose_spec g.2
  have hA_eq : Equicontinuous ((↑) : A → K → ℝ) := by
    intro x U hU
    filter_upwards [hK_eq x U hU] with y hy g
    have hval : (g.1 x, g.1 y) = (f (k_of g) x.1, f (k_of g) y.1) := by
      rw [← hk_of g]
      rfl
    rw [hval]
    exact hy (k_of g)
  have hcomp_cl : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc A h_in_s hA_eq
  obtain ⟨g₀, _, φ, hφ_mono, hφ_tend⟩ :=
    hcomp_cl.isSeqCompact (fun k ↦ subset_closure ⟨k, rfl⟩)
  have hunif : TendstoUniformly (fun j (x : K) ↦ f (φ j) x.1) g₀ atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hφ_tend
  classical
  let g : X → ℝ := fun x ↦ if hx : x ∈ K then g₀ ⟨x, hx⟩ else 0
  have hg_cont : ContinuousOn g K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : K.domRestrict g = g₀ := by
      ext x
      simp [g]
    rw [heq]
    exact g₀.continuous
  have hg_unif : TendstoUniformlyOn (fun j ↦ f (φ j)) g atTop K := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have hge : (g ∘ (↑) : K → ℝ) = g₀ := by
      ext x
      simp [g]
    rw [hge]
    exact hunif
  exact ⟨φ, g, hφ_mono, hg_cont, hg_unif⟩

private lemma continuousOn_masterKernel_past {n : ℕ} (s : ℝ) :
    ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ FractionalHeat.masterKernel s (-q.2) q.1)
      (Set.univ ×ˢ Set.Iio (0 : ℝ)) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ FractionalHeat.masterKernel s (-q.2) q.1) =
      fun q ↦ Real.exp (-‖q.1‖ ^ 2 / (4 * (-q.2))) / (-q.2) ^ ((n : ℝ) / 2 + 1 + s) := by
    ext q
    rw [FractionalHeat.masterKernel_apply, finrank_euclideanSpace_fin]
  rw [heq]
  have hneg : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ -q.2)
      (Set.univ ×ˢ Set.Iio (0 : ℝ)) :=
    continuous_snd.neg.continuousOn
  have hnum : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Real.exp (-‖q.1‖ ^ 2 / (4 * (-q.2)))) (Set.univ ×ˢ Set.Iio (0 : ℝ)) := by
    refine Real.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.div ((continuous_fst.norm.pow 2).neg.continuousOn)
      (continuousOn_const.mul hneg) fun q hq ↦ ?_
    have hq2 : q.2 < 0 := hq.2
    linarith
  refine hnum.div (hneg.rpow_const fun q hq ↦ Or.inl ?_) fun q hq ↦ ?_
  · have hq2 : q.2 < 0 := hq.2
    linarith
  · have hq2 : q.2 < 0 := hq.2
    exact (Real.rpow_pos_of_pos (by linarith) _).ne'

private lemma integral_nonneg_open_eq_zero_imp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K U : Set (E × ℝ)} (hmK : MeasurableSet K) (hUK : U ⊆ K) (hU_open : IsOpen U)
    {g : E × ℝ → ℝ} (hg_cont : ContinuousOn g K) (hg_nn : ∀ q ∈ K, 0 ≤ g q)
    (hg_int : IntegrableOn g K volume) (hg_zero : ∫ q in K, g q = 0) :
    ∀ q ∈ U, g q = 0 := by
  intro q hqU
  by_contra hne
  have hpos : 0 < g q := lt_of_le_of_ne (hg_nn q (hUK hqU)) (Ne.symm hne)
  have hcontAt : ContinuousAt g q :=
    (hg_cont.mono hUK).continuousAt (hU_open.mem_nhds hqU)
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.mp hU_open q hqU
  have hball_lt : ∀ᶠ y in 𝓝 q, g q / 2 < g y :=
    hcontAt.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨r₂, hr₂, hr₂g⟩ := Metric.eventually_nhds_iff_ball.mp hball_lt
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hball_sub : Metric.ball q r ⊆ K :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans (hr₁U.trans hUK)
  have hball_meas : MeasurableSet (Metric.ball q r) := Metric.isOpen_ball.measurableSet
  have hvol_pos : 0 < (volume (Metric.ball q r)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume q hr).ne' measure_ball_lt_top.ne
  have hlow : (g q / 2) * (volume (Metric.ball q r)).toReal ≤ ∫ y in Metric.ball q r, g y := by
    have hconst : (g q / 2) * (volume (Metric.ball q r)).toReal =
        ∫ _ in Metric.ball q r, (g q / 2) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [hconst]
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      (hg_int.mono_set hball_sub) hball_meas fun y hy ↦ ?_
    exact (hr₂g y (Metric.ball_subset_ball (min_le_right _ _) hy)).le
  have hnn : 0 ≤ᵐ[volume.restrict K] g :=
    (ae_restrict_iff' hmK).mpr (Filter.Eventually.of_forall hg_nn)
  have hmono : ∫ y in Metric.ball q r, g y ≤ ∫ y in K, g y :=
    setIntegral_mono_set hg_int hnn hball_sub.eventuallySubset
  have hpos_int : 0 < ∫ y in Metric.ball q r, g y :=
    lt_of_lt_of_le (mul_pos (by linarith) hvol_pos) hlow
  linarith

private lemma masterOperator_bound_of_bdd_Icc {n : ℕ} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |u p| ≤ 1)
    {f : ℝ → ℝ → ℝ}
    (hf_bdd : BddAbove ((fun q : ℝ × ℝ ↦ |f q.1 q.2|) '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)))
    (h_pde : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      FractionalHeat.masterOperator s u p = f p.2 (u p)) :
    ∃ MF ≥ 0, ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      |FractionalHeat.masterOperator s u p| ≤ MF := by
  let S : Set ℝ := (fun q : ℝ × ℝ ↦ |f q.1 q.2|) '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)
  refine ⟨max (sSup S) 0, le_max_right _ _, fun p ↦ ?_⟩
  rw [h_pde p]
  have hmem : (p.2, u p) ∈ Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 := ⟨trivial, abs_le.mp (hu_bdd p)⟩
  exact (le_csSup hf_bdd ⟨(p.2, u p), hmem, rfl⟩).trans (le_max_left _ 0)

/-! ### 2. Step 1: Initial Sliding Comparison for Large Shifts (`slideDiff_nonpos_of_large`) -/

/-- **Section 4 Step 1 (`\eqref{Main1}`–`\eqref{Main5}`)**: for any entire bounded solution `u`
of `(∂_t - Δ)^s u = f(t, u)` satisfying `TendstoUniformlyLastCoord u` and
`IsTailNonincreasing f δ`, and for any direction `ν` with `0 < lastCoord ν`, there exists `a > 0`
such that `slideDiff u ν lam p ≤ 0` everywhere on `ℝ^n × ℝ` for all `lam ≥ 2a / lastCoord ν`. -/
theorem slideDiff_nonpos_of_large {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    (hu_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |u p| ≤ 1)
    (hu_lim : TendstoUniformlyLastCoord u)
    {f : ℝ → ℝ → ℝ} {δ : ℝ} (hf_tail : IsTailNonincreasing f δ)
    (h_pde : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      FractionalHeat.masterOperator s u p = f p.2 (u p))
    {ν : EuclideanSpace ℝ (Fin n)} (hν : 0 < lastCoord ν) :
    ∃ a > 0, ∀ lam : ℝ, 2 * a / lastCoord ν ≤ lam →
      ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, slideDiff u ν lam p ≤ 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨a, ha, h_top, h_bot⟩ := hu_lim.exists_threshold hf_tail.pos
  refine ⟨a, ha, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos (mul_pos zero_lt_two ha) hν) hlam
  have hlam_nu : 2 * a ≤ lam * lastCoord ν := (div_le_iff₀ hν).mp hlam
  have hu_cont : Continuous u := continuousOn_univ.mp hu_loc.continuousOn
  have hu_slow : FractionalHeat.MemSlowlyIncreasing s u :=
    FractionalHeat.MemSlowlyIncreasing.of_bounded hs₀ hu_cont.aestronglyMeasurable
      (M := 1) hu_bdd
  by_contra hneg
  push Not at hneg
  obtain ⟨p₀, hp₀⟩ := hneg
  let S : Set ℝ := Set.range (slideDiff u ν lam)
  have hS_ne : S.Nonempty := ⟨slideDiff u ν lam p₀, p₀, rfl⟩
  have hw_abs_bdd : ∀ p : E × ℝ, |slideDiff u ν lam p| ≤ 2 := fun p ↦ by
    rw [slideDiff_apply]
    have h1 := abs_le.mp (hu_bdd p)
    have h2 := abs_le.mp (hu_bdd (p.1 + lam • ν, p.2))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hS_bdd : BddAbove S := ⟨2, by rintro _ ⟨p, rfl⟩; exact (abs_le.mp (hw_abs_bdd p)).2⟩
  let A : ℝ := sSup S
  have hA_pos : 0 < A := hp₀.trans_le (le_csSup hS_bdd ⟨p₀, rfl⟩)
  obtain ⟨M₀, _, hM₀_top, _⟩ := (tendstoUniformlyLastCoord_iff_eps u).mp hu_lim (A / 4)
    (by positivity)
  let M : ℝ := max M₀ (a + 1)
  let Ω : Set E := {x : E | lastCoord x < M}
  have hΩ_open : IsOpen Ω := isOpen_lt (continuous_lastCoord n) continuous_const
  have hΩ_dens : HasUniformExteriorDensity Ω (1 / 2) := hasUniformExteriorDensity_lastCoord_lt M
  let wbar : E × ℝ → ℝ := fun p ↦ slideDiff u ν lam p - A / 2
  have hw_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ (slideDiff u ν lam) :=
    isLocalParabolicHolder_slideDiff ν lam hu_loc
  have hw_slow : FractionalHeat.MemSlowlyIncreasing s (slideDiff u ν lam) :=
    memSlowlyIncreasing_slideDiff hs₀ ν lam hu_slow
  have hwbar_loc : ParabolicHolder.IsLocalParabolicHolder α (Ω ×ˢ Set.univ) wbar :=
    (hw_loc.sub (ParabolicHolder.IsLocalParabolicHolder.const (hs₀.trans hα) (A / 2))).mono_isOpen
      (hΩ_open.prod isOpen_univ) (subset_univ _)
  have hwbar_slow : FractionalHeat.MemSlowlyIncreasing s wbar :=
    hw_slow.sub (FractionalHeat.MemSlowlyIncreasing.const hs₀ (A / 2))
  have hw_cont : Continuous (slideDiff u ν lam) := continuousOn_univ.mp hw_loc.continuousOn
  have hwbar_usc : UpperSemicontinuousOn wbar (closure Ω ×ˢ Set.univ) :=
    (hw_cont.sub continuous_const).continuousOn.upperSemicontinuousOn
  have hwbar_bdd : BddAbove (wbar '' (Ω ×ˢ Set.univ)) :=
    ⟨2 - A / 2, by
      rintro _ ⟨p, _, rfl⟩
      dsimp only [wbar]
      linarith [(abs_le.mp (hw_abs_bdd p)).2]⟩
  have h_ext : ∀ x ∈ Ωᶜ, ∀ t : ℝ, wbar (x, t) ≤ 0 := fun x hx t ↦ by
    have hxM : M ≤ lastCoord x := not_lt.mp hx
    have hx₀ : M₀ ≤ lastCoord x := (le_max_left M₀ (a + 1)).trans hxM
    have hx_shift : M₀ ≤ lastCoord (x + lam • ν) := by
      rw [lastCoord_add, lastCoord_smul]
      nlinarith
    have hu1 : |u (x, t) - 1| < A / 4 := hM₀_top x t hx₀
    have hu2 : |u (x + lam • ν, t) - 1| < A / 4 := hM₀_top (x + lam • ν) t hx_shift
    have hdiff : slideDiff u ν lam (x, t) < A / 2 := by
      rw [slideDiff_apply]
      linarith [(abs_lt.mp hu1).2, (abs_lt.mp hu2).1]
    dsimp only [wbar]
    linarith
  have hw_op : ∀ p : E × ℝ,
      FractionalHeat.masterOperator s (slideDiff u ν lam) p =
        f p.2 (u p) - f p.2 (u (p.1 + lam • ν, p.2)) := fun p ↦ by
    rw [slideDiff_eq_sub_slideFun,
      FractionalHeat.masterOperator_sub hs₀ hs₁ hα hu_loc hu_slow
        (isLocalParabolicHolder_slideFun_univ ν lam hu_loc)
        (memSlowlyIncreasing_slideFun hs₀ ν lam hu_slow) (mem_univ p),
      masterOperator_slideFun, h_pde p, h_pde (p.1 + lam • ν, p.2)]
  have h_pde_wbar : ∀ x ∈ Ω, ∀ t : ℝ, 0 < wbar (x, t) →
      FractionalHeat.masterOperator s wbar (x, t) ≤ 0 := fun x _ t hwbar_pos ↦ by
    have heq : wbar = fun q ↦ slideDiff u ν lam q - A / 2 := rfl
    rw [heq, FractionalHeat.masterOperator_sub_const, hw_op (x, t)]
    have hlt : u (x + lam • ν, t) < u (x, t) := by
      dsimp only [wbar] at hwbar_pos
      rw [slideDiff_apply] at hwbar_pos
      linarith
    have hu_bds := abs_le.mp (hu_bdd (x, t))
    have hush_bds := abs_le.mp (hu_bdd (x + lam • ν, t))
    have hanti := ((isTailNonincreasing_iff f δ).mp hf_tail).2 t
    by_cases hxn : lastCoord x ≤ -a
    · have hu_top : u (x, t) ≤ -1 + δ := h_bot x t hxn
      have hm1 : u (x + lam • ν, t) ∈ Set.Icc (-1) (-1 + δ) := ⟨hush_bds.1, by linarith⟩
      have hm2 : u (x, t) ∈ Set.Icc (-1) (-1 + δ) := ⟨hu_bds.1, hu_top⟩
      linarith [hanti.1 hm1 hm2 hlt.le]
    · push Not at hxn
      have hshift_ge : a ≤ lastCoord (x + lam • ν) := by
        rw [lastCoord_add, lastCoord_smul]
        linarith
      have hush_bot : 1 - δ ≤ u (x + lam • ν, t) := h_top (x + lam • ν) t hshift_ge
      have hm1 : u (x + lam • ν, t) ∈ Set.Icc (1 - δ) 1 := ⟨hush_bot, hush_bds.2⟩
      have hm2 : u (x, t) ∈ Set.Icc (1 - δ) 1 := ⟨by linarith, hu_bds.2⟩
      linarith [hanti.2 hm1 hm2 hlt.le]
  have hwbar_in : ∀ x ∈ Ω, ∀ t : ℝ, wbar (x, t) ≤ 0 :=
    maximum_principle_unbounded_domain hs₀ hs₁ hα hΩ_open hΩ_dens hwbar_loc hwbar_slow
      hwbar_usc hwbar_bdd h_pde_wbar h_ext
  have hw_le_half : ∀ p : E × ℝ, slideDiff u ν lam p ≤ A / 2 := fun ⟨x, t⟩ ↦ by
    have hle : wbar (x, t) ≤ 0 := by
      by_cases hx : x ∈ Ω
      · exact hwbar_in x hx t
      · exact h_ext x hx t
    dsimp only [wbar] at hle
    linarith
  have hA_le : A ≤ A / 2 := csSup_le hS_ne (by rintro _ ⟨p, rfl⟩; exact hw_le_half p)
  linarith

/-! ### 3. Step 2: Compactness Slab Bound and Infimal Parameter Contradiction -/

private theorem slideDiff_slab_strict_neg_of_pos_inf {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    (hu_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |u p| ≤ 1)
    (hu_lim : TendstoUniformlyLastCoord u)
    {f : ℝ → ℝ → ℝ}
    (hf_bdd : BddAbove ((fun q : ℝ × ℝ ↦ |f q.1 q.2|) '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)))
    (hf_equi : UniformEquicontinuousOn f (Set.Icc (-1 : ℝ) 1))
    (h_pde : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      FractionalHeat.masterOperator s u p = f p.2 (u p))
    {ν : EuclideanSpace ℝ (Fin n)} (hν : 0 < lastCoord ν)
    {lam₀ a : ℝ} (hlam₀ : 0 < lam₀)
    (h_nonpos : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, slideDiff u ν lam₀ p ≤ 0) :
    ∃ m < 0, ∀ x : EuclideanSpace ℝ (Fin n), |lastCoord x| ≤ a → ∀ t : ℝ,
      slideDiff u ν lam₀ (x, t) ≤ m := by
  let E := EuclideanSpace ℝ (Fin n)
  by_contra hneg
  push Not at hneg
  choose xseq hslab tseq hval_gt using fun k : ℕ ↦
    hneg (-(1 / ((k : ℝ) + 1))) (neg_lt_zero.mpr (by positivity))
  let eps : ℕ → ℝ := fun k ↦ 2 / ((k : ℝ) + 1)
  have heps_pos : ∀ k : ℕ, 0 < eps k := fun k ↦ by positivity
  have heps_tend : Tendsto eps atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu_cont : Continuous u := continuousOn_univ.mp hu_loc.continuousOn
  have hu_slow : FractionalHeat.MemSlowlyIncreasing s u :=
    FractionalHeat.MemSlowlyIncreasing.of_bounded hs₀ hu_cont.aestronglyMeasurable
      (M := 1) hu_bdd
  obtain ⟨MF, hMF_nn, hF_bdd⟩ := masterOperator_bound_of_bdd_Icc hu_bdd hf_bdd h_pde
  have hu_trans_eq : UniformEquicontinuous (fun (p q : E × ℝ) ↦ u (q.1 + p.1, q.2 + p.2)) :=
    FractionalHeat.uniformEquicontinuous_translates_of_bdd_masterOperator hs₀ hs₁ hα hu_loc
      zero_le_one hMF_nn hu_bdd hF_bdd
  let ηseq : ℕ → E × ℝ → ℝ := fun k q ↦ canonicalCutoff n (q.1 - xseq k, q.2 - tseq k)
  let wseq : ℕ → E × ℝ → ℝ := fun k q ↦ slideDiff u ν lam₀ q + eps k * ηseq k q
  have hη_Icc : ∀ k q, ηseq k q ∈ Set.Icc 0 1 := fun k q ↦ canonicalCutoff_mem_Icc n _
  have hη_supp : ∀ k q, q ∉ Metric.ball (xseq k) 1 ×ˢ Set.Ioo (tseq k - 1) (tseq k + 1) →
      ηseq k q = 0 := fun k q hq ↦ by
    refine canonicalCutoff_eq_zero_of_notMem n fun hmem ↦ hq ?_
    rw [mem_prod, Metric.mem_ball, dist_eq_norm, mem_Ioo] at hmem ⊢
    exact ⟨by simpa [dist_zero_right] using hmem.1, ⟨by linarith, by linarith⟩⟩
  have hmax_data : ∀ k : ℕ, ∃ xb tb,
      (xb, tb) ∈ Metric.ball (xseq k) 1 ×ˢ Set.Ioo (tseq k - 1) (tseq k + 1) ∧
        0 < wseq k (xb, tb) ∧ wseq k (xb, tb) ≤ eps k ∧
        ∀ q : E × ℝ, wseq k q ≤ wseq k (xb, tb) := fun k ↦ by
    let C : Set (E × ℝ) :=
      Metric.closedBall (xseq k) 1 ×ˢ Set.Icc (tseq k - 1) (tseq k + 1)
    have hC_comp : IsCompact C := (isCompact_closedBall (xseq k) 1).prod isCompact_Icc
    have hk_mem : (xseq k, tseq k) ∈ C :=
      ⟨Metric.mem_closedBall_self zero_le_one, ⟨by linarith, by linarith⟩⟩
    have hC_ne : C.Nonempty := ⟨(xseq k, tseq k), hk_mem⟩
    have hη_cont : Continuous (ηseq k) :=
      (contDiff_canonicalCutoff n).continuous.comp
        ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const))
    have hw_cont : Continuous (wseq k) := by
      have heq : wseq k = fun q ↦ (u q - u (q.1 + lam₀ • ν, q.2)) + eps k * ηseq k q := by
        ext q
        simp only [wseq, slideDiff_apply]
      rw [heq]
      exact (hu_cont.sub (hu_cont.comp ((continuous_fst.add continuous_const).prodMk
        continuous_snd))).add (continuous_const.mul hη_cont)
    obtain ⟨⟨xb, tb⟩, _, hmax_C⟩ := hC_comp.exists_isMaxOn hC_ne hw_cont.continuousOn
    have hk_pos : 0 < wseq k (xseq k, tseq k) := by
      have hη1 : ηseq k (xseq k, tseq k) = 1 := by
        simp [ηseq]
      have hval := hval_gt k
      dsimp only [wseq]
      rw [hη1, mul_one]
      have heps' : eps k = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by
        dsimp only [eps]
        ring
      have hk_pos_div : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hxb_pos : 0 < wseq k (xb, tb) := lt_of_lt_of_le hk_pos (hmax_C hk_mem)
    have hxb_Q : (xb, tb) ∈ Metric.ball (xseq k) 1 ×ˢ Set.Ioo (tseq k - 1) (tseq k + 1) := by
      by_contra hnot
      have h0 : ηseq k (xb, tb) = 0 := hη_supp k (xb, tb) hnot
      have hle : wseq k (xb, tb) ≤ 0 := by
        dsimp only [wseq]
        rw [h0, mul_zero, add_zero]
        exact h_nonpos (xb, tb)
      linarith
    have hxb_le : wseq k (xb, tb) ≤ eps k := by
      dsimp only [wseq]
      have h1 := h_nonpos (xb, tb)
      have h2 := mul_le_of_le_one_right (heps_pos k).le (hη_Icc k (xb, tb)).2
      linarith
    have hglob : ∀ q : E × ℝ, wseq k q ≤ wseq k (xb, tb) := fun q ↦ by
      by_cases hqC : q ∈ C
      · exact hmax_C hqC
      · have hqQ : q ∉ Metric.ball (xseq k) 1 ×ˢ Set.Ioo (tseq k - 1) (tseq k + 1) := fun hq ↦
          hqC ⟨Metric.ball_subset_closedBall hq.1, Ioo_subset_Icc_self hq.2⟩
        have h0 : ηseq k q = 0 := hη_supp k q hqQ
        have hle : wseq k q ≤ 0 := by
          dsimp only [wseq]
          rw [h0, mul_zero, add_zero]
          exact h_nonpos q
        linarith
    exact ⟨xb, tb, hxb_Q, hxb_pos, hxb_le, hglob⟩
  choose xbseq tbseq hxb_Q hxb_pos hxb_le hxb_glob using hmax_data
  let wbar : ℕ → E × ℝ → ℝ := fun k q ↦ wseq k (q.1 + xbseq k, q.2 + tbseq k)
  let useq : ℕ → E × ℝ → ℝ := fun k q ↦ u (q.1 + xbseq k, q.2 + tbseq k)
  have hwbar_op_nn : ∀ k : ℕ, 0 ≤ FractionalHeat.masterOperator s (wbar k) (0, 0) := fun k ↦
    FractionalHeat.masterOperator_nonneg_of_past_max s fun y τ _ ↦ by
      dsimp only [wbar]
      simpa using hxb_glob k (y + xbseq k, τ + tbseq k)
  have hwbar_op_tend :
      Tendsto (fun k : ℕ ↦ FractionalHeat.masterOperator s (wbar k) (0, 0)) atTop (𝓝 0) := by
    have hf_diff_tend : Tendsto (fun k : ℕ ↦
          f (tbseq k) (u (xbseq k, tbseq k)) -
            f (tbseq k) (u (xbseq k + lam₀ • ν, tbseq k))) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hunif_rest : UniformEquicontinuous
          ((Set.Icc (-1 : ℝ) 1).domRestrict ∘ f) :=
        (uniformEquicontinuous_restrict_iff f).mpr hf_equi
      obtain ⟨δ, hδ, hmod⟩ := Metric.uniformEquicontinuous_iff.mp hunif_rest ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((Metric.tendsto_nhds.mp heps_tend) δ hδ)
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hlt_eps : eps k < δ := by
        simpa [Real.dist_eq, abs_of_pos (heps_pos k)] using hN k hk
      have hw_neg : -(eps k) < slideDiff u ν lam₀ (xbseq k, tbseq k) := by
        have hpos := hxb_pos k
        dsimp only [wseq] at hpos
        have hle : eps k * ηseq k (xbseq k, tbseq k) ≤ eps k :=
          mul_le_of_le_one_right (heps_pos k).le (hη_Icc k _).2
        linarith
      have hw_nonpos : slideDiff u ν lam₀ (xbseq k, tbseq k) ≤ 0 :=
        h_nonpos (xbseq k, tbseq k)
      have hdist_u : dist
          (⟨u (xbseq k, tbseq k), abs_le.mp (hu_bdd _)⟩ : Set.Icc (-1 : ℝ) 1)
          (⟨u (xbseq k + lam₀ • ν, tbseq k), abs_le.mp (hu_bdd _)⟩ : Set.Icc (-1 : ℝ) 1) <
          δ := by
        change |u (xbseq k, tbseq k) - u (xbseq k + lam₀ • ν, tbseq k)| < δ
        rw [← slideDiff_apply u ν lam₀ (xbseq k, tbseq k), abs_of_nonpos hw_nonpos]
        linarith
      have hfd := hmod ⟨u (xbseq k, tbseq k), abs_le.mp (hu_bdd _)⟩
        ⟨u (xbseq k + lam₀ • ν, tbseq k), abs_le.mp (hu_bdd _)⟩ hdist_u (tbseq k)
      simpa [Real.dist_eq] using hfd
    have h_op_le : ∀ k : ℕ,
        FractionalHeat.masterOperator s (wbar k) (0, 0) ≤
          (f (tbseq k) (u (xbseq k, tbseq k)) -
            f (tbseq k) (u (xbseq k + lam₀ • ν, tbseq k))) +
            eps k * canonicalCutoffBound n s := fun k ↦ by
      have htrans : FractionalHeat.masterOperator s (wbar k) (0, 0) =
          FractionalHeat.masterOperator s (wseq k) (xbseq k, tbseq k) := by
        simpa [wbar] using
          FractionalHeat.masterOperator_comp_add_right s (xbseq k) (tbseq k) (wseq k) (0, 0)
      have hw_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ (slideDiff u ν lam₀) :=
        isLocalParabolicHolder_slideDiff ν lam₀ hu_loc
      have hw_slow : FractionalHeat.MemSlowlyIncreasing s (slideDiff u ν lam₀) :=
        memSlowlyIncreasing_slideDiff hs₀ ν lam₀ hu_slow
      have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) (ηseq k) :=
        (contDiff_canonicalCutoff n).comp
          ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const))
      have hη_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ (ηseq k) :=
        ParabolicHolder.IsLocalParabolicHolder.of_contDiff (hs₀.trans hα) hη_smooth
      have hη_cpt : HasCompactSupport (ηseq k) := by
        refine HasCompactSupport.of_support_subset_isCompact
          ((isCompact_closedBall (xseq k) 1).prod
            (isCompact_Icc (a := tseq k - 1) (b := tseq k + 1))) fun q hq ↦ ?_
        have hmem : q ∈ Metric.ball (xseq k) 1 ×ˢ Set.Ioo (tseq k - 1) (tseq k + 1) := by
          by_contra hnot
          exact (Function.mem_support.mp hq) (hη_supp k q hnot)
        exact ⟨Metric.ball_subset_closedBall hmem.1, Ioo_subset_Icc_self hmem.2⟩
      have hη_slow : FractionalHeat.MemSlowlyIncreasing s (ηseq k) :=
        FractionalHeat.MemSlowlyIncreasing.of_hasCompactSupport hη_smooth.continuous hη_cpt
      have hsplit : FractionalHeat.masterOperator s (wseq k) (xbseq k, tbseq k) =
          FractionalHeat.masterOperator s (slideDiff u ν lam₀) (xbseq k, tbseq k) +
            eps k * FractionalHeat.masterOperator s (ηseq k) (xbseq k, tbseq k) := by
        have heq : wseq k = slideDiff u ν lam₀ + eps k • ηseq k := rfl
        rw [heq, FractionalHeat.masterOperator_add hs₀ hs₁ hα hw_loc hw_slow
            (hη_loc.smul (eps k)) (hη_slow.smul (eps k)) (mem_univ _),
          FractionalHeat.masterOperator_smul]
      have hsl_op : FractionalHeat.masterOperator s (slideDiff u ν lam₀) (xbseq k, tbseq k) =
          f (tbseq k) (u (xbseq k, tbseq k)) -
            f (tbseq k) (u (xbseq k + lam₀ • ν, tbseq k)) := by
        rw [slideDiff_eq_sub_slideFun,
          FractionalHeat.masterOperator_sub hs₀ hs₁ hα hu_loc hu_slow
            (isLocalParabolicHolder_slideFun_univ ν lam₀ hu_loc)
            (memSlowlyIncreasing_slideFun hs₀ ν lam₀ hu_slow) (mem_univ _),
          masterOperator_slideFun, h_pde _, h_pde _]
      have hη_op : FractionalHeat.masterOperator s (ηseq k) (xbseq k, tbseq k) ≤
          canonicalCutoffBound n s := by
        have hcomp : FractionalHeat.masterOperator s (ηseq k) (xbseq k, tbseq k) =
            FractionalHeat.masterOperator s (canonicalCutoff n)
              (xbseq k - xseq k, tbseq k - tseq k) := by
          have heq : ηseq k = fun q ↦ canonicalCutoff n (q.1 + -xseq k, q.2 + -tseq k) := by
            ext q
            simp [ηseq, sub_eq_add_neg]
          rw [heq, FractionalHeat.masterOperator_comp_add_right]
          simp [sub_eq_add_neg]
        rw [hcomp]
        exact (abs_le.mp (abs_masterOperator_canonicalCutoff_le n hs₀ hs₁ _)).2
      have hmul : eps k * FractionalHeat.masterOperator s (ηseq k) (xbseq k, tbseq k) ≤
          eps k * canonicalCutoffBound n s :=
        mul_le_mul_of_nonneg_left hη_op (heps_pos k).le
      linarith
    have h_rhs_tend : Tendsto (fun k : ℕ ↦
          (f (tbseq k) (u (xbseq k, tbseq k)) -
            f (tbseq k) (u (xbseq k + lam₀ • ν, tbseq k))) +
            eps k * canonicalCutoffBound n s) atTop (𝓝 0) := by
      simpa using hf_diff_tend.add (heps_tend.mul tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds h_rhs_tend hwbar_op_nn h_op_le
  obtain ⟨a_lim, _, h_lim_top, h_lim_bot⟩ :=
    (tendstoUniformlyLastCoord_iff_eps u).mp hu_lim (1 / 4) (by norm_num)
  let d : ℝ := max (a + 1 + a_lim) 1
  let y₀ : E := (-d / lastCoord ν) • ν
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * d / (lam₀ * lastCoord ν))
  have hN_mul : 2 * d < (N : ℝ) * (lam₀ * lastCoord ν) := by
    rwa [div_lt_iff₀ (mul_pos hlam₀ hν)] at hN_gt
  let R : ℝ := max (‖y₀‖ + (N : ℝ) * lam₀ * ‖ν‖ + 2) 3
  have hR_ge3 : 3 ≤ R := le_max_right _ 3
  have hR_pos : 0 < R := by linarith
  let K₁ : Set (E × ℝ) := Metric.closedBall (0 : E) (R + lam₀ * ‖ν‖ + 1) ×ˢ Set.Icc (-R ^ 2) (-2)
  let K₂ : Set (E × ℝ) := Metric.closedBall (0 : E) R ×ˢ Set.Icc (-R ^ 2) (-2)
  let U : Set (E × ℝ) := Metric.ball (0 : E) R ×ˢ Set.Ioo (-R ^ 2) (-2)
  have hK₁_comp : IsCompact K₁ := (isCompact_closedBall _ _).prod isCompact_Icc
  have huseq_cont : ∀ k : ℕ, Continuous (useq k) := fun k ↦
    hu_cont.comp ((continuous_fst.add continuous_const).prodMk
      (continuous_snd.add continuous_const))
  have huseq_bdd : ∀ k q, |useq k q| ≤ 1 := fun k q ↦ hu_bdd _
  have huseq_eq : Equicontinuous useq :=
    hu_trans_eq.equicontinuous.comp (fun k ↦ (xbseq k, tbseq k))
  obtain ⟨φ, uinf, hφ_mono, huinf_cont, huinf_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_of_compact hK₁_comp huseq_cont zero_le_one huseq_bdd huseq_eq
  have hwbar_K₂ : ∀ k : ℕ, ∀ q ∈ K₂,
      wbar k q = useq k q - useq k (q.1 + lam₀ • ν, q.2) ∧
        wbar k q ≤ 0 := fun k q hq ↦ by
    have htb_lt : tbseq k < tseq k + 1 := (hxb_Q k).2.2
    have hq2 : q.2 ≤ -2 := hq.2.2
    have hnot : (q.1 + xbseq k, q.2 + tbseq k) ∉
        Metric.ball (xseq k) 1 ×ˢ Set.Ioo (tseq k - 1) (tseq k + 1) := fun hmem ↦ by
      linarith [hmem.2.1]
    have h0 : ηseq k (q.1 + xbseq k, q.2 + tbseq k) = 0 := hη_supp k _ hnot
    have heq : wbar k q = slideDiff u ν lam₀ (q.1 + xbseq k, q.2 + tbseq k) := by
      dsimp only [wbar, wseq]
      rw [h0, mul_zero, add_zero]
    have hle : wbar k q ≤ 0 := heq ▸ h_nonpos _
    have hdiff : wbar k q = useq k q - useq k (q.1 + lam₀ • ν, q.2) := by
      rw [heq, slideDiff_apply]
      simp only [useq, add_assoc]
      rw [add_comm (xbseq k) (lam₀ • ν)]
    exact ⟨hdiff, hle⟩
  let w_inf : E × ℝ → ℝ := fun q ↦ uinf q - uinf (q.1 + lam₀ • ν, q.2)
  have hK₂_to_K₁ : ∀ q ∈ K₂, (q.1 + lam₀ • ν, q.2) ∈ K₁ := fun q hq ↦ by
    refine ⟨Metric.mem_closedBall.mpr ?_, hq.2⟩
    have hq1 : ‖q.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.1
    rw [dist_zero_right]
    calc
      ‖q.1 + lam₀ • ν‖ ≤ ‖q.1‖ + ‖lam₀ • ν‖ := norm_add_le _ _
      _ = ‖q.1‖ + lam₀ * ‖ν‖ := by rw [norm_smul, Real.norm_of_nonneg hlam₀.le]
      _ ≤ R + lam₀ * ‖ν‖ + 1 := by linarith
  have hK₂_sub_K₁ : K₂ ⊆ K₁ := fun q hq ↦
    ⟨Metric.closedBall_subset_closedBall
      (by linarith [mul_nonneg hlam₀.le (norm_nonneg ν)]) hq.1, hq.2⟩
  have hw_inf_cont : ContinuousOn w_inf K₂ :=
    (huinf_cont.mono hK₂_sub_K₁).sub
      (huinf_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
        hK₂_to_K₁)
  have hw_inf_tend : ∀ q ∈ K₂,
      Tendsto (fun j : ℕ ↦ wbar (φ j) q) atTop (𝓝 (w_inf q)) := fun q hq ↦ by
    have ht1 : Tendsto (fun j : ℕ ↦ useq (φ j) q) atTop (𝓝 (uinf q)) :=
      huinf_unif.tendsto_at (hK₂_sub_K₁ hq)
    have ht2 : Tendsto (fun j : ℕ ↦ useq (φ j) (q.1 + lam₀ • ν, q.2)) atTop
        (𝓝 (uinf (q.1 + lam₀ • ν, q.2))) :=
      huinf_unif.tendsto_at (hK₂_to_K₁ q hq)
    exact (ht1.sub ht2).congr fun j ↦ (hwbar_K₂ (φ j) q hq).1.symm
  have hw_inf_nonpos : ∀ q ∈ K₂, w_inf q ≤ 0 := fun q hq ↦
    le_of_tendsto (hw_inf_tend q hq) (Filter.Eventually.of_forall fun j ↦
      (hwbar_K₂ (φ j) q hq).2)
  let Gseq : ℕ → E × ℝ → ℝ := fun j q ↦
    (-wbar (φ j) q / 2) * FractionalHeat.masterKernel s (-q.2) q.1
  let Ginf : E × ℝ → ℝ := fun q ↦
    (-w_inf q / 2) * FractionalHeat.masterKernel s (-q.2) q.1
  have hmK₂ : MeasurableSet K₂ := isClosed_closedBall.measurableSet.prod measurableSet_Icc
  have hK₂_sub_past : K₂ ⊆ Set.univ ×ˢ Set.Iio (0 : ℝ) :=
    Set.prod_mono (subset_univ _) fun t ht ↦ lt_of_le_of_lt ht.2 (by norm_num)
  have hker_cont_K₂ : ContinuousOn
      (fun q : E × ℝ ↦ FractionalHeat.masterKernel s (-q.2) q.1) K₂ :=
    (continuousOn_masterKernel_past s).mono hK₂_sub_past
  have hK₂_comp : IsCompact K₂ := (isCompact_closedBall _ _).prod isCompact_Icc
  have hK₂_ne : K₂.Nonempty := ⟨(0, -2),
    Metric.mem_closedBall_self hR_pos.le, ⟨by nlinarith, le_rfl⟩⟩
  obtain ⟨q_ker, _, hq_ker_max⟩ := hK₂_comp.exists_isMaxOn hK₂_ne hker_cont_K₂
  let M_ker : ℝ := FractionalHeat.masterKernel s (-q_ker.2) q_ker.1
  have hG_int_bound : ∀ j : ℕ,
      ∫ q in K₂, Gseq j q ≤ (FractionalHeat.masterConst n s)⁻¹ *
        FractionalHeat.masterOperator s (wbar (φ j)) (0, 0) := fun j ↦ by
    let k : ℕ := φ j
    have hw_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ (slideDiff u ν lam₀) :=
      isLocalParabolicHolder_slideDiff ν lam₀ hu_loc
    have hw_slow : FractionalHeat.MemSlowlyIncreasing s (slideDiff u ν lam₀) :=
      memSlowlyIncreasing_slideDiff hs₀ ν lam₀ hu_slow
    have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) (ηseq k) :=
      (contDiff_canonicalCutoff n).comp
        ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const))
    have hη_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ (ηseq k) :=
      ParabolicHolder.IsLocalParabolicHolder.of_contDiff (hs₀.trans hα) hη_smooth
    have hη_cpt : HasCompactSupport (ηseq k) := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall (xseq k) 1).prod
          (isCompact_Icc (a := tseq k - 1) (b := tseq k + 1))) fun q hq ↦ ?_
      have hmem : q ∈ Metric.ball (xseq k) 1 ×ˢ Set.Ioo (tseq k - 1) (tseq k + 1) := by
        by_contra hnot
        exact (Function.mem_support.mp hq) (hη_supp k q hnot)
      exact ⟨Metric.ball_subset_closedBall hmem.1, Ioo_subset_Icc_self hmem.2⟩
    have hη_slow : FractionalHeat.MemSlowlyIncreasing s (ηseq k) :=
      FractionalHeat.MemSlowlyIncreasing.of_hasCompactSupport hη_smooth.continuous hη_cpt
    have hwbar_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ (wbar k) := by
      have heq : wbar k = fun q ↦ (slideDiff u ν lam₀ + eps k • ηseq k)
          (q.1 + xbseq k, q.2 + tbseq k) := rfl
      rw [heq]
      exact (hw_loc.add (hη_loc.smul (eps k))).comp_add_right (xbseq k) (tbseq k)
    have hwbar_slow : FractionalHeat.MemSlowlyIncreasing s (wbar k) := by
      have heq : wbar k = fun q ↦ (slideDiff u ν lam₀ + eps k • ηseq k)
          (q.1 + xbseq k, q.2 + tbseq k) := rfl
      rw [heq]
      exact (hw_slow.add (hη_slow.smul (eps k))).comp_add_right hs₀ (xbseq k) (tbseq k)
    let Fsymm : E × ℝ → ℝ := fun q ↦
      ((2 * wbar k (0, 0) - wbar k (q.1, q.2) - wbar k (-q.1, q.2)) / 2) *
        FractionalHeat.masterKernel s (-q.2) q.1
    have hsymm_int : IntegrableOn Fsymm (Set.univ ×ˢ Set.Iio (0 : ℝ)) volume := by
      simpa [Fsymm] using
        FractionalHeat.integrableOn_symm_masterKernel hs₀ hs₁ hα hwbar_loc hwbar_slow
          (mem_univ ((0 : E), (0 : ℝ)))
    have hrep : FractionalHeat.masterOperator s (wbar k) (0, 0) =
        FractionalHeat.masterConst n s * ∫ q in Set.univ ×ˢ Set.Iio (0 : ℝ), Fsymm q := by
      have h0 := FractionalHeat.masterOperator_eq_symm_integral hs₀ hs₁ hα hwbar_loc hwbar_slow
        (mem_univ ((0 : E), (0 : ℝ)))
      rw [finrank_euclideanSpace_fin] at h0
      simpa only [Fsymm, zero_add, zero_sub] using h0
    have hF_nn_past : ∀ q ∈ Set.univ ×ˢ Set.Iio (0 : ℝ), 0 ≤ Fsymm q := fun q hq ↦ by
      have h1 : wbar k (q.1, q.2) ≤ wbar k (0, 0) := by
        dsimp only [wbar]; simpa using hxb_glob k (q.1 + xbseq k, q.2 + tbseq k)
      have h2 : wbar k (-q.1, q.2) ≤ wbar k (0, 0) := by
        dsimp only [wbar]; simpa using hxb_glob k (-q.1 + xbseq k, q.2 + tbseq k)
      have hk_nn : 0 ≤ FractionalHeat.masterKernel s (-q.2) q.1 :=
        FractionalHeat.masterKernel_nonneg (by have := mem_Iio.mp hq.2; linarith) q.1
      exact mul_nonneg (by linarith) hk_nn
    have hmono_set : ∫ q in K₂, Fsymm q ≤ ∫ q in Set.univ ×ˢ Set.Iio (0 : ℝ), Fsymm q :=
      setIntegral_mono_set hsymm_int
        ((ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Iio)).mpr
          (Filter.Eventually.of_forall hF_nn_past))
        hK₂_sub_past.eventuallySubset
    have hG_le_F : ∀ q ∈ K₂, Gseq j q ≤ Fsymm q := fun q hq ↦ by
      have h0_pos : 0 ≤ wbar k (0, 0) := by
        dsimp only [wbar]
        simpa using (hxb_pos k).le
      have h2 : wbar k (-q.1, q.2) ≤ wbar k (0, 0) := by
        dsimp only [wbar]; simpa using hxb_glob k (-q.1 + xbseq k, q.2 + tbseq k)
      have hq2_neg : q.2 < 0 := by
        have := (hK₂_sub_past hq).2
        rw [Set.mem_Iio] at this
        exact this
      have hk_nn : 0 ≤ FractionalHeat.masterKernel s (-q.2) q.1 :=
        FractionalHeat.masterKernel_nonneg (by linarith) q.1
      have hcoef : -wbar k q / 2 ≤
          (2 * wbar k (0, 0) - wbar k (q.1, q.2) - wbar k (-q.1, q.2)) / 2 := by
        linarith
      exact mul_le_mul_of_nonneg_right hcoef hk_nn
    have hG_cont : ContinuousOn (Gseq j) K₂ := by
      have hw_cont : Continuous (wbar k) := by
        have hη_cont : Continuous (ηseq k) :=
          (contDiff_canonicalCutoff n).continuous.comp
            ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const))
        have hwseq_cont : Continuous (wseq k) := by
          have heq : wseq k = fun q ↦ (u q - u (q.1 + lam₀ • ν, q.2)) + eps k * ηseq k q := by
            ext q
            simp only [wseq, slideDiff_apply]
          rw [heq]
          exact (hu_cont.sub (hu_cont.comp ((continuous_fst.add continuous_const).prodMk
            continuous_snd))).add (continuous_const.mul hη_cont)
        exact hwseq_cont.comp ((continuous_fst.add continuous_const).prodMk
          (continuous_snd.add continuous_const))
      exact ((hw_cont.neg.div_const 2).continuousOn).mul hker_cont_K₂
    have hG_int : IntegrableOn (Gseq j) K₂ volume :=
      hG_cont.integrableOn_compact hK₂_comp
    have hmono_fn : ∫ q in K₂, Gseq j q ≤ ∫ q in K₂, Fsymm q :=
      setIntegral_mono_on hG_int (hsymm_int.mono_set hK₂_sub_past) hmK₂ hG_le_F
    have hC_pos : 0 < FractionalHeat.masterConst n s :=
      FractionalHeat.masterConst_pos n hs₀ hs₁
    have hdiv : ∫ q in Set.univ ×ˢ Set.Iio (0 : ℝ), Fsymm q =
        (FractionalHeat.masterConst n s)⁻¹ * FractionalHeat.masterOperator s (wbar k) (0, 0) := by
      rw [hrep, inv_mul_cancel_left₀ hC_pos.ne']
    linarith
  have hG_nn : ∀ j : ℕ, ∀ q ∈ K₂, 0 ≤ Gseq j q := fun j q hq ↦ by
    have hw_le : wbar (φ j) q ≤ 0 := (hwbar_K₂ (φ j) q hq).2
    have hq2_neg : q.2 < 0 := by
      have := (hK₂_sub_past hq).2
      rw [Set.mem_Iio] at this
      exact this
    have hk_nn : 0 ≤ FractionalHeat.masterKernel s (-q.2) q.1 :=
      FractionalHeat.masterKernel_nonneg (by linarith) q.1
    exact mul_nonneg (by linarith) hk_nn
  have hG_tend_zero : Tendsto (fun j : ℕ ↦ ∫ q in K₂, Gseq j q) atTop (𝓝 0) := by
    have hG_int_nn : ∀ j : ℕ, 0 ≤ ∫ q in K₂, Gseq j q := fun j ↦
      setIntegral_nonneg hmK₂ (hG_nn j)
    have h_rhs : Tendsto (fun j : ℕ ↦ (FractionalHeat.masterConst n s)⁻¹ *
        FractionalHeat.masterOperator s (wbar (φ j)) (0, 0)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hwbar_op_tend.comp hφ_mono.tendsto_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs hG_int_nn
      hG_int_bound
  have hG_dom_tend : Tendsto (fun j : ℕ ↦ ∫ q in K₂, Gseq j q) atTop
      (𝓝 (∫ q in K₂, Ginf q)) := by
    have hK₂_lt_top : volume K₂ < ⊤ := hK₂_comp.measure_lt_top
    have hG_meas : ∀ j : ℕ, AEStronglyMeasurable (Gseq j) (volume.restrict K₂) := fun j ↦ by
      have hw_cont : Continuous (wbar (φ j)) := by
        have hη_cont : Continuous (ηseq (φ j)) :=
          (contDiff_canonicalCutoff n).continuous.comp
            ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const))
        have hwseq_cont : Continuous (wseq (φ j)) := by
          have heq : wseq (φ j) = fun q ↦
              (u q - u (q.1 + lam₀ • ν, q.2)) + eps (φ j) * ηseq (φ j) q := by
            ext q
            simp only [wseq, slideDiff_apply]
          rw [heq]
          exact (hu_cont.sub (hu_cont.comp ((continuous_fst.add continuous_const).prodMk
            continuous_snd))).add (continuous_const.mul hη_cont)
        exact hwseq_cont.comp ((continuous_fst.add continuous_const).prodMk
          (continuous_snd.add continuous_const))
      exact (((hw_cont.neg.div_const 2).continuousOn).mul hker_cont_K₂).aestronglyMeasurable
        hmK₂
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ |M_ker|) hG_meas
      (integrableOn_const hK₂_lt_top.ne)
      (fun j ↦ (ae_restrict_iff' hmK₂).mpr (Filter.Eventually.of_forall fun q hq ↦ by
        have hwa : |wbar (φ j) q| ≤ 2 := by
          rw [(hwbar_K₂ (φ j) q hq).1]
          have h1 := abs_le.mp (huseq_bdd (φ j) q)
          have h2 := abs_le.mp (huseq_bdd (φ j) (q.1 + lam₀ • ν, q.2))
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hq2_neg : q.2 < 0 := by
          have := (hK₂_sub_past hq).2
          rw [Set.mem_Iio] at this
          exact this
        have hk_nn : 0 ≤ FractionalHeat.masterKernel s (-q.2) q.1 :=
          FractionalHeat.masterKernel_nonneg (by linarith) q.1
        have hk_le : FractionalHeat.masterKernel s (-q.2) q.1 ≤ M_ker := hq_ker_max hq
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn]
        calc
          |-wbar (φ j) q / 2| * FractionalHeat.masterKernel s (-q.2) q.1
            ≤ (2 / 2) * M_ker := by
              refine mul_le_mul ?_ hk_le hk_nn (by norm_num)
              rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith [(abs_le.mp hwa).1, (abs_le.mp hwa).2]
          _ ≤ |M_ker| := by rw [div_self two_ne_zero, one_mul]; exact le_abs_self M_ker))
      ((ae_restrict_iff' hmK₂).mpr (Filter.Eventually.of_forall fun q hq ↦
        (((hw_inf_tend q hq).neg.div_const 2).mul tendsto_const_nhds)))
  have hGinf_zero : ∫ q in K₂, Ginf q = 0 := tendsto_nhds_unique hG_dom_tend hG_tend_zero
  have hGinf_cont : ContinuousOn Ginf K₂ :=
    ((hw_inf_cont.neg.div_const 2)).mul hker_cont_K₂
  have hGinf_nn : ∀ q ∈ K₂, 0 ≤ Ginf q := fun q hq ↦ by
    have hq2_neg : q.2 < 0 := by
      have := (hK₂_sub_past hq).2
      rw [Set.mem_Iio] at this
      exact this
    have hk_nn : 0 ≤ FractionalHeat.masterKernel s (-q.2) q.1 :=
      FractionalHeat.masterKernel_nonneg (by linarith) q.1
    exact mul_nonneg (by linarith [hw_inf_nonpos q hq]) hk_nn
  have hGinf_int : IntegrableOn Ginf K₂ volume := hGinf_cont.integrableOn_compact hK₂_comp
  have hU_sub : U ⊆ K₂ := Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self
  have hU_open : IsOpen U := Metric.isOpen_ball.prod isOpen_Ioo
  have hU_zero := integral_nonneg_open_eq_zero_imp hmK₂ hU_sub hU_open hGinf_cont hGinf_nn
    hGinf_int hGinf_zero
  have huinf_period : ∀ q ∈ U, uinf q = uinf (q.1 + lam₀ • ν, q.2) := fun q hq ↦ by
    have hz := hU_zero q hq
    have hk_pos : FractionalHeat.masterKernel s (-q.2) q.1 ≠ 0 :=
      (FractionalHeat.masterKernel_pos
        (by have := (hK₂_sub_past (hU_sub hq)).2; rw [Set.mem_Iio] at this; linarith) q.1).ne'
    have hnum := (mul_eq_zero.mp hz).resolve_right hk_pos
    dsimp only [w_inf] at hnum
    linarith
  let step : ℕ → E := fun i ↦ y₀ + (i : ℝ) • (lam₀ • ν)
  have hstep_mem : ∀ i ≤ N, (step i, (-3 : ℝ)) ∈ U := fun i hi ↦ by
    refine ⟨Metric.mem_ball.mpr ?_, ⟨by nlinarith, by norm_num⟩⟩
    rw [dist_zero_right]
    have hnorm : ‖step i‖ ≤ ‖y₀‖ + (N : ℝ) * lam₀ * ‖ν‖ := calc
      ‖step i‖ ≤ ‖y₀‖ + ‖(i : ℝ) • (lam₀ • ν)‖ := norm_add_le _ _
      _ = ‖y₀‖ + (i : ℝ) * (lam₀ * ‖ν‖) := by
        rw [norm_smul (i : ℝ) (lam₀ • ν), norm_smul lam₀ ν,
          Real.norm_of_nonneg (Nat.cast_nonneg i), Real.norm_of_nonneg hlam₀.le]
      _ ≤ ‖y₀‖ + (N : ℝ) * (lam₀ * ‖ν‖) := by
        gcongr
      _ = ‖y₀‖ + (N : ℝ) * lam₀ * ‖ν‖ := by ring
    linarith [le_max_left (‖y₀‖ + (N : ℝ) * lam₀ * ‖ν‖ + 2) 3]
  have hchain : ∀ i ≤ N, uinf (step i, -3) = uinf (step 0, -3) := fun i hi ↦ by
    induction i with
    | zero => rfl
    | succ m ih =>
      have hm_lt : m ≤ N := Nat.le_of_succ_le hi
      have heq := huinf_period (step m, -3) (hstep_mem m hm_lt)
      have hsucc : step (m + 1) = step m + lam₀ • ν := by
        dsimp only [step]
        push_cast
        rw [add_smul, one_smul, add_assoc]
      rw [hsucc, ← heq, ih hm_lt]
  have hlast_xb : ∀ k : ℕ, |lastCoord (xbseq k)| ≤ a + 1 := fun k ↦ by
    have h1 := norm_lastCoord_le (xbseq k - xseq k)
    have h2 : ‖xbseq k - xseq k‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using (hxb_Q k).1
    have h3 := abs_le.mp (hslab k)
    have h4 : |lastCoord (xbseq k - xseq k)| < 1 := lt_of_le_of_lt h1 h2
    rw [lastCoord_sub] at h4
    exact abs_le.mpr ⟨by linarith [(abs_lt.mp h4).1], by linarith [(abs_lt.mp h4).2]⟩
  have hy₀_coord : lastCoord y₀ = -d := by
    simp only [y₀, lastCoord_smul]
    field_simp [hν.ne']
  have hbot_val : uinf (step 0, -3) ≤ -3 / 4 := by
    have hmem : (step 0, (-3 : ℝ)) ∈ K₁ := hK₂_sub_K₁ (hU_sub (hstep_mem 0 (Nat.zero_le N)))
    have ht := huinf_unif.tendsto_at hmem
    refine le_of_tendsto ht (Filter.Eventually.of_forall fun j ↦ ?_)
    have hcoord : lastCoord (step 0 + xbseq (φ j)) ≤ -a_lim := by
      have hxb := (abs_le.mp (hlast_xb (φ j))).2
      rw [lastCoord_add]
      dsimp only [step]
      rw [Nat.cast_zero, zero_smul, add_zero, hy₀_coord]
      linarith [le_max_left (a + 1 + a_lim) 1]
    have hbd := (abs_lt.mp (h_lim_bot (step 0 + xbseq (φ j)) (-3 + tbseq (φ j)) hcoord)).2
    dsimp only [useq]
    linarith
  have htop_val : 3 / 4 ≤ uinf (step N, -3) := by
    have hmem : (step N, (-3 : ℝ)) ∈ K₁ := hK₂_sub_K₁ (hU_sub (hstep_mem N le_rfl))
    have ht := huinf_unif.tendsto_at hmem
    refine ge_of_tendsto ht (Filter.Eventually.of_forall fun j ↦ ?_)
    have hcoord : a_lim ≤ lastCoord (step N + xbseq (φ j)) := by
      have hxb := (abs_le.mp (hlast_xb (φ j))).1
      have hstepN : lastCoord (step N) = -d + (N : ℝ) * (lam₀ * lastCoord ν) := by
        dsimp only [step, y₀]
        rw [lastCoord_add, lastCoord_smul, lastCoord_smul, lastCoord_smul]
        field_simp [hν.ne']
      rw [lastCoord_add, hstepN]
      have hd1 : a + 1 + a_lim ≤ d := le_max_left _ 1
      linarith [hN_mul]
    have hbd := (abs_lt.mp (h_lim_top (step N + xbseq (φ j)) (-3 + tbseq (φ j)) hcoord)).1
    dsimp only [useq]
    linarith
  linarith [hchain N le_rfl]

private theorem slideDiff_nonpos_of_slab_nonpos {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    (hu_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |u p| ≤ 1)
    (hu_lim : TendstoUniformlyLastCoord u)
    {f : ℝ → ℝ → ℝ} {δ : ℝ} (hf_tail : IsTailNonincreasing f δ)
    (h_pde : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      FractionalHeat.masterOperator s u p = f p.2 (u p))
    {ν : EuclideanSpace ℝ (Fin n)} (hν : 0 < lastCoord ν)
    {lam₀ μ a : ℝ} (hμ_pos : 0 < μ) (hμ_le : μ ≤ lam₀) (_ha : 0 < a)
    (ha_top : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, a ≤ lastCoord x → 1 - δ ≤ u (x, t))
    (ha_bot : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, lastCoord x ≤ -a → u (x, t) ≤ -1 + δ)
    (h_slab : ∀ x : EuclideanSpace ℝ (Fin n), |lastCoord x| ≤ a → ∀ t : ℝ,
      slideDiff u ν μ (x, t) ≤ 0) :
    ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, slideDiff u ν μ p ≤ 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hu_cont : Continuous u := continuousOn_univ.mp hu_loc.continuousOn
  have hu_slow : FractionalHeat.MemSlowlyIncreasing s u :=
    FractionalHeat.MemSlowlyIncreasing.of_bounded hs₀ hu_cont.aestronglyMeasurable
      (M := 1) hu_bdd
  by_contra hneg
  push Not at hneg
  obtain ⟨p₀, hp₀⟩ := hneg
  let S : Set ℝ := Set.range (slideDiff u ν μ)
  have hS_ne : S.Nonempty := ⟨slideDiff u ν μ p₀, p₀, rfl⟩
  have hw_abs_bdd : ∀ p : E × ℝ, |slideDiff u ν μ p| ≤ 2 := fun p ↦ by
    rw [slideDiff_apply]
    have h1 := abs_le.mp (hu_bdd p)
    have h2 := abs_le.mp (hu_bdd (p.1 + μ • ν, p.2))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hS_bdd : BddAbove S := ⟨2, by rintro _ ⟨p, rfl⟩; exact (abs_le.mp (hw_abs_bdd p)).2⟩
  let A : ℝ := sSup S
  have hA_pos : 0 < A := hp₀.trans_le (le_csSup hS_bdd ⟨p₀, rfl⟩)
  obtain ⟨M₀, _, hM₀_top, hM₀_bot⟩ :=
    (tendstoUniformlyLastCoord_iff_eps u).mp hu_lim (A / 4) (by positivity)
  let M : ℝ := max (M₀ + lam₀ * lastCoord ν) (a + 1)
  let Ω : Set E := {x : E | a < |lastCoord x| ∧ |lastCoord x| < M}
  have hcont_abs : Continuous (fun x : E ↦ |lastCoord x|) := (continuous_lastCoord n).abs
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const hcont_abs).inter (isOpen_lt hcont_abs continuous_const)
  have hΩ_dens : HasUniformExteriorDensity Ω 1 := hasUniformExteriorDensity_lastCoord_doubleSlab a M
  let v : E × ℝ → ℝ := fun p ↦ slideDiff u ν μ p - A / 2
  have hw_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ (slideDiff u ν μ) :=
    isLocalParabolicHolder_slideDiff ν μ hu_loc
  have hw_slow : FractionalHeat.MemSlowlyIncreasing s (slideDiff u ν μ) :=
    memSlowlyIncreasing_slideDiff hs₀ ν μ hu_slow
  have hv_loc : ParabolicHolder.IsLocalParabolicHolder α (Ω ×ˢ Set.univ) v :=
    (hw_loc.sub (ParabolicHolder.IsLocalParabolicHolder.const (hs₀.trans hα) (A / 2))).mono_isOpen
      (hΩ_open.prod isOpen_univ) (subset_univ _)
  have hv_slow : FractionalHeat.MemSlowlyIncreasing s v :=
    hw_slow.sub (FractionalHeat.MemSlowlyIncreasing.const hs₀ (A / 2))
  have hw_cont : Continuous (slideDiff u ν μ) := continuousOn_univ.mp hw_loc.continuousOn
  have hv_usc : UpperSemicontinuousOn v (closure Ω ×ˢ Set.univ) :=
    (hw_cont.sub continuous_const).continuousOn.upperSemicontinuousOn
  have hv_bdd : BddAbove (v '' (Ω ×ˢ Set.univ)) :=
    ⟨2 - A / 2, by
      rintro _ ⟨p, _, rfl⟩
      dsimp only [v]
      linarith [(abs_le.mp (hw_abs_bdd p)).2]⟩
  have h_ext : ∀ x ∈ Ωᶜ, ∀ t : ℝ, v (x, t) ≤ 0 := fun x hx t ↦ by
    have hcases : |lastCoord x| ≤ a ∨ M ≤ |lastCoord x| := by
      rw [mem_compl_iff] at hx
      change ¬ (a < |lastCoord x| ∧ |lastCoord x| < M) at hx
      rw [not_and_or, not_lt, not_lt] at hx
      exact hx
    rcases hcases with hle_a | hge_M
    · dsimp only [v]
      linarith [h_slab x hle_a t]
    · have hM₁ : M₀ + lam₀ * lastCoord ν ≤ M := le_max_left _ _
      rcases le_abs.mp hge_M with hx_top | hx_bot
      · have hx₀ : M₀ ≤ lastCoord x := by nlinarith
        have hx_shift : M₀ ≤ lastCoord (x + μ • ν) := by
          rw [lastCoord_add, lastCoord_smul]
          nlinarith
        have hu1 := hM₀_top x t hx₀
        have hu2 := hM₀_top (x + μ • ν) t hx_shift
        dsimp only [v]
        rw [slideDiff_apply]
        linarith [(abs_lt.mp hu1).2, (abs_lt.mp hu2).1]
      · have hx₀ : lastCoord x ≤ -M₀ := by nlinarith
        have hx_shift : lastCoord (x + μ • ν) ≤ -M₀ := by
          rw [lastCoord_add, lastCoord_smul]
          nlinarith
        have hu1 := hM₀_bot x t hx₀
        have hu2 := hM₀_bot (x + μ • ν) t hx_shift
        dsimp only [v]
        rw [slideDiff_apply]
        linarith [(abs_lt.mp hu1).2, (abs_lt.mp hu2).1]
  have hw_op : ∀ p : E × ℝ,
      FractionalHeat.masterOperator s (slideDiff u ν μ) p =
        f p.2 (u p) - f p.2 (u (p.1 + μ • ν, p.2)) := fun p ↦ by
    rw [slideDiff_eq_sub_slideFun,
      FractionalHeat.masterOperator_sub hs₀ hs₁ hα hu_loc hu_slow
        (isLocalParabolicHolder_slideFun_univ ν μ hu_loc)
        (memSlowlyIncreasing_slideFun hs₀ ν μ hu_slow) (mem_univ p),
      masterOperator_slideFun, h_pde p, h_pde (p.1 + μ • ν, p.2)]
  have h_pde_v : ∀ x ∈ Ω, ∀ t : ℝ, 0 < v (x, t) →
      FractionalHeat.masterOperator s v (x, t) ≤ 0 := fun x hx t hv_pos ↦ by
    have heq : v = fun q ↦ slideDiff u ν μ q - A / 2 := rfl
    rw [heq, FractionalHeat.masterOperator_sub_const, hw_op (x, t)]
    have hlt : u (x + μ • ν, t) < u (x, t) := by
      dsimp only [v] at hv_pos
      rw [slideDiff_apply] at hv_pos
      linarith
    have hu_bds := abs_le.mp (hu_bdd (x, t))
    have hush_bds := abs_le.mp (hu_bdd (x + μ • ν, t))
    have hanti := (isTailNonincreasing_iff f δ).mp hf_tail |>.2 t
    rcases lt_abs.mp hx.1 with hxn_pos | hxn_neg
    · have hush_ge : 1 - δ ≤ u (x + μ • ν, t) := by
        apply ha_top
        rw [lastCoord_add, lastCoord_smul]
        nlinarith
      have hm1 : u (x + μ • ν, t) ∈ Set.Icc (1 - δ) 1 := ⟨hush_ge, hush_bds.2⟩
      have hm2 : u (x, t) ∈ Set.Icc (1 - δ) 1 := ⟨by linarith, hu_bds.2⟩
      linarith [hanti.2 hm1 hm2 hlt.le]
    · have hu_le : u (x, t) ≤ -1 + δ := ha_bot x t (by linarith)
      have hm1 : u (x + μ • ν, t) ∈ Set.Icc (-1) (-1 + δ) := ⟨hush_bds.1, by linarith⟩
      have hm2 : u (x, t) ∈ Set.Icc (-1) (-1 + δ) := ⟨hu_bds.1, hu_le⟩
      linarith [hanti.1 hm1 hm2 hlt.le]
  have hv_in : ∀ x ∈ Ω, ∀ t : ℝ, v (x, t) ≤ 0 :=
    maximum_principle_unbounded_domain hs₀ hs₁ hα hΩ_open hΩ_dens hv_loc hv_slow
      hv_usc hv_bdd h_pde_v h_ext
  have hw_le_half : ∀ p : E × ℝ, slideDiff u ν μ p ≤ A / 2 := fun ⟨x, t⟩ ↦ by
    have hle : v (x, t) ≤ 0 := by
      by_cases hx : x ∈ Ω
      · exact hv_in x hx t
      · exact h_ext x hx t
    dsimp only [v] at hle
    linarith
  have hA_le : A ≤ A / 2 := csSup_le hS_ne (by rintro _ ⟨p, rfl⟩; exact hw_le_half p)
  linarith

/-- **Section 4 Step 2 (weak monotonicity, `\eqref{Main15}`)**: under the repaired uniform-in-`t`
boundedness and equicontinuity hypotheses on `f`, any entire solution of `(∂_t - Δ)^s u = f(t, u)`
satisfying `TendstoUniformlyLastCoord u` and `IsTailNonincreasing f δ` satisfies
`u(x, t) ≤ u(x + λ ν, t)` for all `λ ≥ 0` and every `ν` with `0 < lastCoord ν`. -/
theorem slideDiff_nonpos {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    (hu_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |u p| ≤ 1)
    (hu_lim : TendstoUniformlyLastCoord u)
    {f : ℝ → ℝ → ℝ} {δ : ℝ}
    (hf_bdd : BddAbove ((fun q : ℝ × ℝ ↦ |f q.1 q.2|) '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)))
    (hf_equi : UniformEquicontinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_tail : IsTailNonincreasing f δ)
    (h_pde : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      FractionalHeat.masterOperator s u p = f p.2 (u p))
    {ν : EuclideanSpace ℝ (Fin n)} (hν : 0 < lastCoord ν) :
    ∀ lam : ℝ, 0 ≤ lam → ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, slideDiff u ν lam p ≤ 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨a₀, ha₀, hlarge⟩ :=
    slideDiff_nonpos_of_large hs₀ hs₁ hα hu_loc hu_bdd hu_lim hf_tail h_pde hν
  obtain ⟨a₁, ha₁, h_top, h_bot⟩ := hu_lim.exists_threshold hf_tail.pos
  let a : ℝ := max a₀ a₁
  have ha : 0 < a := lt_of_lt_of_le ha₀ (le_max_left a₀ a₁)
  have ha_top' : ∀ x : E, ∀ t : ℝ, a ≤ lastCoord x → 1 - δ ≤ u (x, t) := fun x t hx ↦
    h_top x t ((le_max_right a₀ a₁).trans hx)
  have ha_bot' : ∀ x : E, ∀ t : ℝ, lastCoord x ≤ -a → u (x, t) ≤ -1 + δ := fun x t hx ↦
    h_bot x t (by linarith [le_max_right a₀ a₁])
  let S_lam : Set ℝ := {lam : ℝ | 0 ≤ lam ∧ ∀ μ : ℝ, lam ≤ μ → ∀ p : E × ℝ, slideDiff u ν μ p ≤ 0}
  have hS_ne : S_lam.Nonempty := by
    refine ⟨2 * a / lastCoord ν, div_nonneg (by positivity) hν.le, fun μ hμ p ↦ ?_⟩
    exact hlarge μ ((div_le_div_of_nonneg_right (by linarith [le_max_left a₀ a₁]) hν.le).trans hμ) p
  have hS_bdd : BddBelow S_lam := ⟨0, fun _ h ↦ h.1⟩
  let lam₀ : ℝ := sInf S_lam
  have hlam₀_nn : 0 ≤ lam₀ := le_csInf hS_ne fun _ h ↦ h.1
  have hu_cont : Continuous u := continuousOn_univ.mp hu_loc.continuousOn
  have hlam₀_mem : lam₀ ∈ S_lam := by
    refine ⟨hlam₀_nn, fun μ hμ p ↦ ?_⟩
    rcases eq_or_lt_of_le hμ with rfl | hlt
    · have hseq : ∀ k : ℕ, ∃ νk ∈ S_lam, νk < lam₀ + 1 / ((k : ℝ) + 1) := fun k ↦ by
        by_contra hnot
        push Not at hnot
        have hle : lam₀ + 1 / ((k : ℝ) + 1) ≤ lam₀ := le_csInf hS_ne hnot
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      choose νseq hν_mem hν_lt using hseq
      have h_one_div : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hν_tend : Tendsto νseq atTop (𝓝 lam₀) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using (tendsto_const_nhds (x := lam₀)).add h_one_div)
          (fun k ↦ csInf_le hS_bdd (hν_mem k)) (fun k ↦ (hν_lt k).le)
      have hdiff_tend : Tendsto (fun k : ℕ ↦ slideDiff u ν (νseq k) p) atTop
          (𝓝 (slideDiff u ν lam₀ p)) := by
        have harg : Tendsto (fun k : ℕ ↦ (p.1 + νseq k • ν, p.2)) atTop
            (𝓝 (p.1 + lam₀ • ν, p.2)) :=
          ((tendsto_const_nhds (x := p.1)).add (hν_tend.smul_const ν)).prodMk_nhds
            (tendsto_const_nhds (x := p.2))
        have hsub : Tendsto (fun k : ℕ ↦ u p - u (p.1 + νseq k • ν, p.2)) atTop
            (𝓝 (u p - u (p.1 + lam₀ • ν, p.2))) :=
          (tendsto_const_nhds (x := u p)).sub (hu_cont.continuousAt.tendsto.comp harg)
        simpa only [slideDiff_apply] using hsub
      exact le_of_tendsto hdiff_tend (Filter.Eventually.of_forall fun k ↦
        (hν_mem k).2 (νseq k) le_rfl p)
    · obtain ⟨ν', hν'_mem, hν'_lt⟩ : ∃ ν' ∈ S_lam, ν' < μ := by
        by_contra hnot
        push Not at hnot
        have hle : μ ≤ lam₀ := le_csInf hS_ne hnot
        linarith
      exact hν'_mem.2 μ hν'_lt.le p
  have hlam₀_zero : lam₀ = 0 := by
    by_contra hne
    have hlam₀_pos : 0 < lam₀ := lt_of_le_of_ne hlam₀_nn (Ne.symm hne)
    obtain ⟨m, hm_neg, hm_slab⟩ :=
      slideDiff_slab_strict_neg_of_pos_inf hs₀ hs₁ hα hu_loc hu_bdd hu_lim hf_bdd hf_equi h_pde
        hν hlam₀_pos (hlam₀_mem.2 lam₀ le_rfl)
    obtain ⟨MF, hMF_nn, hF_bdd⟩ := masterOperator_bound_of_bdd_Icc hu_bdd hf_bdd h_pde
    have hu_unif : UniformContinuous u :=
      FractionalHeat.uniformContinuous_of_bdd_masterOperator hs₀ hs₁ hα hu_loc zero_le_one hMF_nn
        hu_bdd hF_bdd
    obtain ⟨δ₁, hδ₁_pos, hmod⟩ := Metric.uniformContinuous_iff.mp hu_unif ((-m) / 2) (by linarith)
    have hν_norm_pos : 0 < ‖ν‖ := lt_of_lt_of_le hν ((le_abs_self _).trans (norm_lastCoord_le ν))
    let ε : ℝ := min (δ₁ / (2 * ‖ν‖)) (lam₀ / 2)
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hε_lt : lam₀ - ε < lam₀ := by linarith
    have h_step : ∀ μ : ℝ, lam₀ - ε ≤ μ → ∀ p : E × ℝ, slideDiff u ν μ p ≤ 0 := fun μ hμ ↦ by
      rcases le_or_gt lam₀ μ with hge | hlt
      · exact hlam₀_mem.2 μ hge
      · have hμ_pos : 0 < μ := by linarith [min_le_right (δ₁ / (2 * ‖ν‖)) (lam₀ / 2)]
        refine slideDiff_nonpos_of_slab_nonpos hs₀ hs₁ hα hu_loc hu_bdd hu_lim hf_tail h_pde hν
          hμ_pos hlt.le ha ha_top' ha_bot' fun x hx t ↦ ?_
        have hdist : dist (x + μ • ν, t) (x + lam₀ • ν, t) < δ₁ := by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨?_, by simpa using hδ₁_pos⟩
          rw [dist_eq_norm]
          have hsub_eq : (x + μ • ν) - (x + lam₀ • ν) = (μ - lam₀) • ν := by
            rw [sub_smul]
            abel
          rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]
          have h1 : -(μ - lam₀) ≤ δ₁ / (2 * ‖ν‖) := by
            have hle1 : ε ≤ δ₁ / (2 * ‖ν‖) := min_le_left _ _
            linarith
          have h2 : -(μ - lam₀) * ‖ν‖ ≤ (δ₁ / (2 * ‖ν‖)) * ‖ν‖ :=
            mul_le_mul_of_nonneg_right h1 hν_norm_pos.le
          have h3 : (δ₁ / (2 * ‖ν‖)) * ‖ν‖ = δ₁ / 2 := by
            field_simp [hν_norm_pos.ne']
          linarith
        have hu_close : |u (x + μ • ν, t) - u (x + lam₀ • ν, t)| < (-m) / 2 := by
          simpa [Real.dist_eq] using hmod hdist
        have hslab := hm_slab x hx t
        rw [slideDiff_apply] at hslab ⊢
        dsimp only at hslab ⊢
        linarith [(abs_lt.mp hu_close).1, (abs_lt.mp hu_close).2]
    have hmem_new : lam₀ - ε ∈ S_lam :=
      ⟨by linarith [min_le_right (δ₁ / (2 * ‖ν‖)) (lam₀ / 2)], h_step⟩
    have hle : lam₀ ≤ lam₀ - ε := csInf_le hS_bdd hmem_new
    linarith
  intro lam hlam p
  rw [← hlam₀_zero] at hlam
  exact hlam₀_mem.2 lam hlam p

/-! ### 4. Strict Directional and Vertical Monotonicity (`\eqref{Main21}`) -/

/-- **Section 4 Step 2 (strict directional monotonicity, `\eqref{Main21}`)**: under the hypotheses
of `slideDiff_nonpos`, `u(x, t) < u(x + λ ν, t)` everywhere on `ℝ^n × ℝ` for every `λ > 0` and
every direction `ν` with `0 < lastCoord ν`. -/
theorem slideDiff_neg {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    (hu_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |u p| ≤ 1)
    (hu_lim : TendstoUniformlyLastCoord u)
    {f : ℝ → ℝ → ℝ} {δ : ℝ}
    (hf_bdd : BddAbove ((fun q : ℝ × ℝ ↦ |f q.1 q.2|) '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)))
    (hf_equi : UniformEquicontinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_tail : IsTailNonincreasing f δ)
    (h_pde : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      FractionalHeat.masterOperator s u p = f p.2 (u p))
    {ν : EuclideanSpace ℝ (Fin n)} (hν : 0 < lastCoord ν)
    {lam : ℝ} (hlam : 0 < lam) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    slideDiff u ν lam p < 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hnonpos : ∀ q : E × ℝ, slideDiff u ν lam q ≤ 0 :=
    slideDiff_nonpos hs₀ hs₁ hα hu_loc hu_bdd hu_lim hf_bdd hf_equi hf_tail h_pde hν lam hlam.le
  refine lt_of_le_of_ne (hnonpos p) ?_
  intro hzero
  rcases p with ⟨x₀, t₀⟩
  have hu_eq : u (x₀, t₀) = u (x₀ + lam • ν, t₀) := by
    rw [slideDiff_apply] at hzero
    linarith
  have hu_cont : Continuous u := continuousOn_univ.mp hu_loc.continuousOn
  have hu_slow : FractionalHeat.MemSlowlyIncreasing s u :=
    FractionalHeat.MemSlowlyIncreasing.of_bounded hs₀ hu_cont.aestronglyMeasurable
      (M := 1) hu_bdd
  let w : E × ℝ → ℝ := slideDiff u ν lam
  have hw_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ w :=
    isLocalParabolicHolder_slideDiff ν lam hu_loc
  have hw_slow : FractionalHeat.MemSlowlyIncreasing s w :=
    memSlowlyIncreasing_slideDiff hs₀ ν lam hu_slow
  have hw_cont : Continuous w := continuousOn_univ.mp hw_loc.continuousOn
  have hmax : ∀ y : E, ∀ τ < t₀, w (y, τ) ≤ w (x₀, t₀) := fun y τ _ ↦ by
    change slideDiff u ν lam (y, τ) ≤ slideDiff u ν lam (x₀, t₀)
    rw [hzero]
    exact hnonpos (y, τ)
  have hop_zero : FractionalHeat.masterOperator s w (x₀, t₀) = 0 := by
    dsimp only [w]
    rw [slideDiff_eq_sub_slideFun,
      FractionalHeat.masterOperator_sub hs₀ hs₁ hα hu_loc hu_slow
        (isLocalParabolicHolder_slideFun_univ ν lam hu_loc)
        (memSlowlyIncreasing_slideFun hs₀ ν lam hu_slow) (mem_univ (x₀, t₀)),
      masterOperator_slideFun, h_pde _, h_pde _, hu_eq, sub_self]
  let V : Set (E × ℝ) := Set.univ ×ˢ Set.Iio t₀
  have heq_past := FractionalHeat.eq_on_past_of_masterOperator_eq_zero hs₀ hs₁ hα hw_loc hw_slow
    (mem_univ (x₀, t₀)) hmax hop_zero (V := V) Subset.rfl (isOpen_univ.prod isOpen_Iio)
    hw_cont.continuousOn
  have hper : ∀ y : E, u (y, t₀ - 1) = u (y + lam • ν, t₀ - 1) := fun y ↦ by
    have hq := (heq_past (y, t₀ - 1) ⟨trivial, by simp⟩).trans hzero
    dsimp only [w] at hq
    rw [slideDiff_apply] at hq
    linarith
  obtain ⟨a_lim, _, h_top, h_bot⟩ :=
    (tendstoUniformlyLastCoord_iff_eps u).mp hu_lim (1 / 4) (by norm_num)
  let y₀ : E := (-a_lim / lastCoord ν) • ν
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * a_lim / (lam * lastCoord ν))
  have hN_mul : 2 * a_lim < (N : ℝ) * (lam * lastCoord ν) := by
    rwa [div_lt_iff₀ (mul_pos hlam hν)] at hN_gt
  have hchain : ∀ i : ℕ, u (y₀ + (i : ℝ) • (lam • ν), t₀ - 1) = u (y₀, t₀ - 1) := fun i ↦ by
    induction i with
    | zero => simp
    | succ m ih =>
      have hsucc : y₀ + ((m + 1 : ℕ) : ℝ) • (lam • ν) =
          (y₀ + (m : ℝ) • (lam • ν)) + lam • ν := by
        push_cast
        rw [add_smul, one_smul, add_assoc]
      rw [hsucc, ← hper _, ih]
  have hy₀_coord : lastCoord y₀ = -a_lim := by
    simp only [y₀, lastCoord_smul]
    field_simp [hν.ne']
  have hy₀_val : u (y₀, t₀ - 1) < -3 / 4 := by
    have hu_b := h_bot y₀ (t₀ - 1) (le_of_eq hy₀_coord)
    linarith [(abs_lt.mp hu_b).2]
  have htop_coord : a_lim < lastCoord (y₀ + (N : ℝ) • (lam • ν)) := by
    rw [lastCoord_add, hy₀_coord, lastCoord_smul, lastCoord_smul]
    linarith
  have htop_val : 3 / 4 < u (y₀ + (N : ℝ) • (lam • ν), t₀ - 1) := by
    have hu_t := h_top (y₀ + (N : ℝ) • (lam • ν)) (t₀ - 1) htop_coord.le
    linarith [(abs_lt.mp hu_t).1]
  linarith [hchain N]

/-- Vertical strict sliding negativity `vertSlideDiff u lam p < 0` for all `lam > 0`. -/
theorem vertSlideDiff_neg {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    (hu_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |u p| ≤ 1)
    (hu_lim : TendstoUniformlyLastCoord u)
    {f : ℝ → ℝ → ℝ} {δ : ℝ}
    (hf_bdd : BddAbove ((fun q : ℝ × ℝ ↦ |f q.1 q.2|) '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)))
    (hf_equi : UniformEquicontinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_tail : IsTailNonincreasing f δ)
    (h_pde : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      FractionalHeat.masterOperator s u p = f p.2 (u p))
    {lam : ℝ} (hlam : 0 < lam) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    vertSlideDiff u lam p < 0 := by
  rw [vertSlideDiff_eq_slideDiff]
  exact slideDiff_neg hs₀ hs₁ hα hu_loc hu_bdd hu_lim hf_bdd hf_equi hf_tail h_pde
    (by simp : 0 < lastCoord (basisLast n)) hlam p

/-- Strict monotonicity of `x_n ↦ u(x', x_n, t)` for every fixed `(x', t) ∈ ℝ^{n-1} × ℝ`. -/
theorem strictMono_lastCoord_of_masterEquation {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    (hu_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |u p| ≤ 1)
    (hu_lim : TendstoUniformlyLastCoord u)
    {f : ℝ → ℝ → ℝ} {δ : ℝ}
    (hf_bdd : BddAbove ((fun q : ℝ × ℝ ↦ |f q.1 q.2|) '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)))
    (hf_equi : UniformEquicontinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_tail : IsTailNonincreasing f δ)
    (h_pde : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      FractionalHeat.masterOperator s u p = f p.2 (u p))
    (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    StrictMono (fun xn : ℝ ↦ u (splitCoords x' xn, t)) := fun a b hab ↦ by
  have hv := vertSlideDiff_neg hs₀ hs₁ hα hu_loc hu_bdd hu_lim hf_bdd hf_equi hf_tail h_pde
    (sub_pos.mpr hab) (splitCoords x' a, t)
  rw [vertSlideDiff_eq_shiftLast, shiftLast_splitCoords, add_sub_cancel] at hv
  linarith

end

end Papers.arxiv_2304_07888
