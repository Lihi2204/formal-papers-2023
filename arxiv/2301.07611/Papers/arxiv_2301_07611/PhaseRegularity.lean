module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2301_07611.Defs
public import Papers.arxiv_2301_07611.PeriodicLift
public import TauCeti.Analysis.PDE.Regularity.Interior
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Holder.JetBounds
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.Ellipticity.ConstantCoefficient
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.PDE.Regularity.Hessian.Classical
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Basic
import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Function.LocalRepresentative
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Phase Sets, Morrey Continuity Boost, and Higher Elliptic Regularity

Interior regularity infrastructure supporting Section 5 part 2 of
`JMFM_resubmission.tex` (`arXiv:2301.07611v2`):

* Canonical $\mathbb{R}^3$ phase sets `unsatPhaseSet`, `satPhaseSet`, `nonInterfaceSet` and their
  interior `Opens` (`unsatPhaseOpens`, `satPhaseOpens`, `nonInterfaceOpens`) defined via the
  precise representative `liftPartial3 p`.
* Restricted-torus $L^p$ lifting `memLp_ball_comp_toTorus_of_memLp_restrict`.
* Supercritical Morrey continuity and local `(1 - 3 / q)`-Hölder boost for $H^1$ functions with
  $L^q_{\mathrm{loc}}$ weak gradient
  (`continuousOn_locally_holder_preciseRepresentative_of_hasWeakFDerivOn`).
* Constant-coefficient $C^{k+2,\alpha}_{\mathrm{loc}}$ Schauder bootstrap
  (`const_elliptic_higher_reg`).
* Spectral $H^2$ and pointwise weak-derivative embedding for smooth periodic functions
  (`smooth_torus_cont_to_H2`).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric Set
open TopologicalSpace Topology UnitAddTorus
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

private lemma twoPi_pos_pr : 0 < 2 * Real.pi := Real.two_pi_pos

/-! ### 1. Canonical Phase Sets and Torus-to-Ball $L^p$ Lifting -/

/-- Precise representative on $\mathbb{R}^3$ of the periodic lift of $\partial_3 p$. -/
def liftPartial3 (p : ZeroMeanH1Dot) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  TauCeti.MeasureTheory.preciseRepresentative volume
    (liftTorus (partialDeriv 2 p.toH1).val) x

/-- Definitional unfolding of `liftPartial3`. -/
theorem liftPartial3_def (p : ZeroMeanH1Dot) :
    liftPartial3 p = TauCeti.MeasureTheory.preciseRepresentative volume
      (liftTorus (partialDeriv 2 p.toH1).val) := by rfl

/-- Unsaturated phase $\{M < \partial_3 p\}$ on $\mathbb{R}^3$. -/
def unsatPhaseSet (M_cont : C(T3, ℝ)) (p : ZeroMeanH1Dot) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | M_cont (toTorus x) < liftPartial3 p x}

/-- Definitional unfolding of `unsatPhaseSet`. -/
theorem unsatPhaseSet_def (M_cont : C(T3, ℝ)) (p : ZeroMeanH1Dot) :
    unsatPhaseSet M_cont p = {x | M_cont (toTorus x) < liftPartial3 p x} := by rfl

/-- Membership characterization for `unsatPhaseSet`. -/
@[simp]
theorem mem_unsatPhaseSet (M_cont : C(T3, ℝ)) (p : ZeroMeanH1Dot)
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ unsatPhaseSet M_cont p ↔ M_cont (toTorus x) < liftPartial3 p x := by rfl

/-- Saturated phase $\{\partial_3 p < M\}$ on $\mathbb{R}^3$. -/
def satPhaseSet (M_cont : C(T3, ℝ)) (p : ZeroMeanH1Dot) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | liftPartial3 p x < M_cont (toTorus x)}

/-- Definitional unfolding of `satPhaseSet`. -/
theorem satPhaseSet_def (M_cont : C(T3, ℝ)) (p : ZeroMeanH1Dot) :
    satPhaseSet M_cont p = {x | liftPartial3 p x < M_cont (toTorus x)} := by rfl

/-- Membership characterization for `satPhaseSet`. -/
@[simp]
theorem mem_satPhaseSet (M_cont : C(T3, ℝ)) (p : ZeroMeanH1Dot)
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ satPhaseSet M_cont p ↔ liftPartial3 p x < M_cont (toTorus x) := by rfl

/-- Non-interface locus $\{M \ne \partial_3 p\}$ on $\mathbb{R}^3$. -/
def nonInterfaceSet (M_cont : C(T3, ℝ)) (p : ZeroMeanH1Dot) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | M_cont (toTorus x) ≠ liftPartial3 p x}

/-- Definitional unfolding of `nonInterfaceSet`. -/
theorem nonInterfaceSet_def (M_cont : C(T3, ℝ)) (p : ZeroMeanH1Dot) :
    nonInterfaceSet M_cont p = {x | M_cont (toTorus x) ≠ liftPartial3 p x} := by rfl

/-- Membership characterization for `nonInterfaceSet`. -/
@[simp]
theorem mem_nonInterfaceSet (M_cont : C(T3, ℝ)) (p : ZeroMeanH1Dot)
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ nonInterfaceSet M_cont p ↔ M_cont (toTorus x) ≠ liftPartial3 p x := by rfl

/-- The non-interface locus is the union of the unsaturated and saturated phases. -/
theorem nonInterfaceSet_eq_union (M_cont : C(T3, ℝ)) (p : ZeroMeanH1Dot) :
    nonInterfaceSet M_cont p = unsatPhaseSet M_cont p ∪ satPhaseSet M_cont p := by
  ext x; exact ne_iff_lt_or_gt

/-- Open unsaturated phase on $\mathbb{R}^3$. -/
def unsatPhaseOpens (M_cont : C(T3, ℝ)) (p : ZeroMeanH1Dot) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  TopologicalSpace.Opens.interior (unsatPhaseSet M_cont p)

/-- Open saturated phase on $\mathbb{R}^3$. -/
def satPhaseOpens (M_cont : C(T3, ℝ)) (p : ZeroMeanH1Dot) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  TopologicalSpace.Opens.interior (satPhaseSet M_cont p)

/-- Open non-interface locus on $\mathbb{R}^3$. -/
def nonInterfaceOpens (M_cont : C(T3, ℝ)) (p : ZeroMeanH1Dot) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  TopologicalSpace.Opens.interior (nonInterfaceSet M_cont p)

/-- `unsatPhaseOpens ≤ nonInterfaceOpens`. -/
theorem unsatPhaseOpens_le_nonInterfaceOpens (M_cont : C(T3, ℝ)) (p : ZeroMeanH1Dot) :
    unsatPhaseOpens M_cont p ≤ nonInterfaceOpens M_cont p :=
  interior_mono (nonInterfaceSet_eq_union M_cont p ▸ Set.subset_union_left)

/-- `satPhaseOpens ≤ nonInterfaceOpens`. -/
theorem satPhaseOpens_le_nonInterfaceOpens (M_cont : C(T3, ℝ)) (p : ZeroMeanH1Dot) :
    satPhaseOpens M_cont p ≤ nonInterfaceOpens M_cont p :=
  interior_mono (nonInterfaceSet_eq_union M_cont p ▸ Set.subset_union_right)

/-- When `gradH1 p.toH1 =ᵐ G` for continuous `G`, `liftPartial3 p x` agrees everywhere with
`G (toTorus x) 2`. -/
theorem liftPartial3_eq_of_ae_continuous {p : ZeroMeanH1Dot}
    {G : C(T3, EuclideanSpace ℝ (Fin 3))} (hG_ae : gradH1 p.toH1 =ᵐ[torusMeasure] G)
    (x : EuclideanSpace ℝ (Fin 3)) :
    liftPartial3 p x = G (toTorus x) 2 := by
  have hloc : LocallyIntegrableOn (liftTorus (partialDeriv 2 p.toH1).val) Set.univ volume := by
    intro y _
    have : IsFiniteMeasure (volume.restrict (Metric.ball y 1)) := ⟨by simp [measure_ball_lt_top]⟩
    refine ⟨Metric.ball y 1, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y one_pos), ?_⟩
    exact (memLp_liftTorus_of_isBounded Metric.isBounded_ball
      (Lp.memLp (partialDeriv 2 p.toH1).val)).integrable one_le_two
  have hae : liftTorus (partialDeriv 2 p.toH1).val =ᵐ[volume.restrict Set.univ]
      fun y ↦ G (toTorus y) 2 := by
    rw [Measure.restrict_univ]
    refine (ae_liftTorus hG_ae).mono fun y hy ↦ ?_
    simpa only [liftTorus_apply, gradH1_apply] using congrArg (fun v ↦ v 2) hy
  have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ G (toTorus y) 2) Set.univ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      (G.continuous.comp continuous_toTorus)).continuousOn
  exact TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn isOpen_univ hloc hae hcont
    (Set.mem_univ x)

/-- Openness and `Opens` carrier equality for `unsatPhaseSet`, `satPhaseSet`, and
`nonInterfaceSet` under continuous gradient `G`. -/
theorem phaseSets_isOpen_of_ae_continuous (M_cont : C(T3, ℝ)) {p : ZeroMeanH1Dot}
    {G : C(T3, EuclideanSpace ℝ (Fin 3))} (hG_ae : gradH1 p.toH1 =ᵐ[torusMeasure] G) :
    IsOpen (unsatPhaseSet M_cont p) ∧ IsOpen (satPhaseSet M_cont p) ∧
    IsOpen (nonInterfaceSet M_cont p) ∧
    (unsatPhaseOpens M_cont p : Set _) = unsatPhaseSet M_cont p ∧
    (satPhaseOpens M_cont p : Set _) = satPhaseSet M_cont p ∧
    (nonInterfaceOpens M_cont p : Set _) = nonInterfaceSet M_cont p := by
  have hlp : ∀ x, liftPartial3 p x = G (toTorus x) 2 := liftPartial3_eq_of_ae_continuous hG_ae
  have hu : IsOpen (unsatPhaseSet M_cont p) := by
    have hpre : unsatPhaseSet M_cont p =
        {x : EuclideanSpace ℝ (Fin 3) | M_cont (toTorus x) < G (toTorus x) 2} := by
      ext x; simp [hlp x]
    rw [hpre]
    exact isOpen_lt (M_cont.continuous.comp continuous_toTorus)
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        (G.continuous.comp continuous_toTorus))
  have hs : IsOpen (satPhaseSet M_cont p) := by
    have hpre : satPhaseSet M_cont p =
        {x : EuclideanSpace ℝ (Fin 3) | G (toTorus x) 2 < M_cont (toTorus x)} := by
      ext x; simp [hlp x]
    rw [hpre]
    exact isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      (G.continuous.comp continuous_toTorus)) (M_cont.continuous.comp continuous_toTorus)
  have hn : IsOpen (nonInterfaceSet M_cont p) := by
    rw [nonInterfaceSet_eq_union]; exact hu.union hs
  exact ⟨hu, hs, hn, hu.interior_eq, hs.interior_eq, hn.interior_eq⟩

/-- Lift restricted `L^p(torusMeasure.restrict S)` integrability to a Euclidean ball
`ball x₀ r ⊆ toTorus ⁻¹' S'` (`r ≤ π`) when `S =ᵐ[torusMeasure] S'`. -/
theorem memLp_ball_comp_toTorus_of_memLp_restrict {E : Type*} [NormedAddCommGroup E]
    {S S' : Set T3} (hS' : MeasurableSet S') (hS_ae : S =ᵐ[torusMeasure] S')
    {f : T3 → E} {p : ℝ≥0∞} (hf : MemLp f p (torusMeasure.restrict S))
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hball : Metric.ball x₀ r ⊆ toTorus ⁻¹' S') (hr : r ≤ Real.pi) :
    MemLp (fun x ↦ f (toTorus x)) p (volume.restrict (Metric.ball x₀ r)) := by
  have hres : torusMeasure.restrict S = torusMeasure.restrict S' := Measure.restrict_congr_set hS_ae
  have hle :
      Measure.map toTorus (volume.restrict (Metric.ball x₀ r)) ≤ torusMeasure.restrict S := by
    rw [hres]
    refine Measure.le_iff.2 fun T hT ↦ ?_
    rw [Measure.map_apply measurable_toTorus hT, Measure.restrict_apply hT]
    calc (volume.restrict (Metric.ball x₀ r)) (toTorus ⁻¹' T)
        = (volume.restrict (Metric.ball x₀ r)) (toTorus ⁻¹' (T ∩ S')) := by
          rw [Measure.restrict_apply (measurable_toTorus hT),
            Measure.restrict_apply (measurable_toTorus (hT.inter hS'))]
          congr 1; ext x; exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨⟨hx1, hball hx2⟩, hx2⟩,
            fun ⟨⟨hx1, _⟩, hx2⟩ ↦ ⟨hx1, hx2⟩⟩
      _ = Measure.map toTorus (volume.restrict (Metric.ball x₀ r)) (T ∩ S') :=
          (Measure.map_apply measurable_toTorus (hT.inter hS')).symm
      _ ≤ torusMeasure (T ∩ S') := map_toTorus_restrict_ball_le x₀ hr (T ∩ S')
  exact (memLp_map_measure_iff (hf.mono_measure hle).aestronglyMeasurable
    measurable_toTorus.aemeasurable).1 (hf.mono_measure hle)

/-! ### 2. Morrey $L^2 + \nabla \in L^q$ Continuity and $(1 - 3 / q)$-Hölder Boost -/

private lemma norm_innerSL_eq_self (v : EuclideanSpace ℝ (Fin 3)) :
    ‖innerSL ℝ v‖ = ‖v‖ := by
  simp

/-- If `f ∈ L²_loc(Ω)` has weak gradient `df ∈ L^q_loc(Ω)` for `q > 3`, then its precise
representative is continuous and locally `(1 - 3 / q)`-Hölder on `Ω`, and agrees a.e. with `f`. -/
theorem continuousOn_locally_holder_preciseRepresentative_of_hasWeakFDerivOn
    {q : ℝ} (hq : 3 < q) {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {df : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf_loc : ∀ x ∈ Omega, ∃ R > 0, Metric.ball x R ⊆ (Omega : Set _) ∧
      MemLp f 2 (volume.restrict (Metric.ball x R)) ∧
      MemLp df (ENNReal.ofReal q) (volume.restrict (Metric.ball x R)))
    (hweak : TauCeti.HasWeakFDerivOn volume Omega f (fun x ↦ innerSL ℝ (df x))) :
    ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative volume f) Omega ∧
    f =ᵐ[volume.restrict (Omega : Set _)]
      TauCeti.MeasureTheory.preciseRepresentative volume f ∧
    ∀ x ∈ Omega, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal (1 - 3 / q))
        (TauCeti.MeasureTheory.preciseRepresentative volume f) T := by
  have hα_pos : 0 < 1 - 3 / q := sub_pos.2 ((div_lt_one (by linarith)).2 hq)
  have hae : f =ᵐ[volume.restrict (Omega : Set _)]
      TauCeti.MeasureTheory.preciseRepresentative volume f :=
    TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative Omega.isOpen
      hweak.locallyIntegrableOn
  have hhol_pt : ∀ x ∈ Omega, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal (1 - 3 / q))
        (TauCeti.MeasureTheory.preciseRepresentative volume f) T := by
    intro x hx
    obtain ⟨R, hR, hRO, hf2, hdfq⟩ := hf_loc x hx
    let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball x R, Metric.isOpen_ball⟩
    let B₁ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball x (R / 2), Metric.isOpen_ball⟩
    let B₂ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball x (R / 4), Metric.isOpen_ball⟩
    have hBO : B ≤ Omega := hRO
    have hB₁_cb : closure (B₁ : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        (B : Set (EuclideanSpace ℝ (Fin 3))) :=
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hR))
    have hB₁_sub : (B₁ : Set (EuclideanSpace ℝ (Fin 3))) ⊆ (B : Set _) := by
      dsimp only [B₁, B]; exact Metric.ball_subset_ball (by linarith)
    have hB₂_sub : (B₂ : Set (EuclideanSpace ℝ (Fin 3))) ⊆ (B₁ : Set _) := by
      dsimp only [B₂, B₁]; exact Metric.ball_subset_ball (by linarith)
    have hB₂_csub : Metric.closedBall x (R / 4) ⊆ (B₁ : Set (EuclideanSpace ℝ (Fin 3))) := by
      dsimp only [B₁]; exact closedBall_subset_ball (by linarith)
    have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hfinB : Fact (volume (B : Set (EuclideanSpace ℝ (Fin 3))) < ⊤) :=
      ⟨by dsimp only [B]; exact measure_ball_lt_top⟩
    have hdf2 : MemLp df 2 (volume.restrict (B : Set _)) := hdfq.mono_exponent h2q
    have hD2 : MemLp (fun y ↦ innerSL ℝ (df y)) 2 (volume.restrict (B : Set _)) := by
      refine MemLp.of_le_mul (c := 1) hdf2 ?_ (Eventually.of_forall fun y ↦ ?_)
      · exact ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).continuous.comp_aestronglyMeasurable
          hdf2.aestronglyMeasurable)
      · rw [one_mul, norm_innerSL_eq_self]
    obtain ⟨u2, hu2_ae, -⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hf2 hD2 (hweak.mono hBO)
    have hexp : (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ =
        (2 : ℝ≥0∞)⁻¹ := by
      rw [finrank_euclideanSpace_fin, Nat.cast_ofNat,
        show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
        show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hu6 : MemLp (TauCeti.W1p.value u2) 6 (volume.restrict (B₁ : Set _)) :=
      TauCeti.W1p.memLp_value_of_isCompact_closure (by simp) hexp
        ((isCompact_closedBall x (R / 2)).of_isClosed_subset isClosed_closure
          closure_ball_subset_closedBall) hB₁_cb (le_rfl : (6 : ℝ≥0∞) ≤ 6) u2
    have hf6 : MemLp f 6 (volume.restrict (B₁ : Set _)) :=
      hu6.ae_eq (ae_restrict_of_ae_restrict_of_subset hB₁_sub hu2_ae)
    let p₁ : ℝ := min q 6
    have hp₁_gt : 3 < p₁ := lt_min hq (by norm_num)
    have hp₁_le_6 : ENNReal.ofReal p₁ ≤ (6 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_ofNat 6]; exact ENNReal.ofReal_le_ofReal (min_le_right q 6)
    have hp₁_le_q : ENNReal.ofReal p₁ ≤ ENNReal.ofReal q :=
      ENNReal.ofReal_le_ofReal (min_le_left q 6)
    have hp₁_ge1 : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p₁) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
    have hfinB₁ : Fact (volume (B₁ : Set (EuclideanSpace ℝ (Fin 3))) < ⊤) :=
      ⟨by dsimp only [B₁]; exact measure_ball_lt_top⟩
    have hf_p1 : MemLp f (ENNReal.ofReal p₁) (volume.restrict (B₁ : Set _)) :=
      hf6.mono_exponent hp₁_le_6
    have hdf_p1 : MemLp df (ENNReal.ofReal p₁) (volume.restrict (B₁ : Set _)) :=
      (hdfq.mono_measure (Measure.restrict_mono hB₁_sub le_rfl)).mono_exponent hp₁_le_q
    have hD_p1 : MemLp (fun y ↦ innerSL ℝ (df y)) (ENNReal.ofReal p₁)
        (volume.restrict (B₁ : Set _)) := by
      refine MemLp.of_le_mul (c := 1) hdf_p1 ?_ (Eventually.of_forall fun y ↦ ?_)
      · exact ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).continuous.comp_aestronglyMeasurable
          hdf_p1.aestronglyMeasurable)
      · rw [one_mul, norm_innerSL_eq_self]
    obtain ⟨u1, hu1_ae, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      hf_p1 hD_p1 (hweak.mono (hB₁_sub.trans hBO))
    have hdim_p1 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞) < ENNReal.ofReal p₁ := by
      rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_natCast 3]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hp₁_gt
    have hu1_cont : ContinuousOn
        (TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value u1)) B₁ :=
      TauCeti.W1p.continuousOn_preciseRepresentative hdim_p1 u1
    have hf_eq_u1 : Set.EqOn (TauCeti.MeasureTheory.preciseRepresentative volume f)
        (TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value u1)) B₁ :=
      fun y hy ↦ TauCeti.MeasureTheory.preciseRepresentative_congr_ae_nhds (B₁.isOpen.mem_nhds hy)
        hu1_ae.symm
    have hf_cont_B1 : ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative volume f) B₁ :=
      hu1_cont.congr hf_eq_u1
    obtain ⟨C, hC_bd⟩ := (isCompact_closedBall x (R / 4)).exists_bound_of_continuousOn
      (hf_cont_B1.mono hB₂_csub)
    have hfq_B2 : MemLp f (ENNReal.ofReal q) (volume.restrict (B₂ : Set _)) := by
      have hae_B2 : f =ᵐ[volume.restrict (B₂ : Set _)]
          TauCeti.MeasureTheory.preciseRepresentative volume f :=
        ae_restrict_of_ae_restrict_of_subset (hB₂_sub.trans (hB₁_sub.trans hBO)) hae
      have hpr_mem : MemLp (TauCeti.MeasureTheory.preciseRepresentative volume f)
          (ENNReal.ofReal q) (volume.restrict (B₂ : Set _)) := by
        have hfinB₂ : IsFiniteMeasure (volume.restrict (B₂ : Set (EuclideanSpace ℝ (Fin 3)))) :=
          isFiniteMeasure_restrict.2 (by dsimp only [B₂]; exact measure_ball_lt_top.ne)
        refine MemLp.of_bound ?_ C ?_
        · exact (hf_cont_B1.mono hB₂_sub).aestronglyMeasurable B₂.isOpen.measurableSet
        · filter_upwards [ae_restrict_mem B₂.isOpen.measurableSet] with y hy
          exact hC_bd y (ball_subset_closedBall hy)
      exact hpr_mem.ae_eq hae_B2.symm
    have hq_ge1 : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
    have hdf_B2 : MemLp df (ENNReal.ofReal q) (volume.restrict (B₂ : Set _)) :=
      hdfq.mono_measure (Measure.restrict_mono (hB₂_sub.trans hB₁_sub) le_rfl)
    have hD_B2 : MemLp (fun y ↦ innerSL ℝ (df y)) (ENNReal.ofReal q)
        (volume.restrict (B₂ : Set _)) := by
      refine MemLp.of_le_mul (c := 1) hdf_B2 ?_ (Eventually.of_forall fun y ↦ ?_)
      · exact ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).continuous.comp_aestronglyMeasurable
          hdf_B2.aestronglyMeasurable)
      · rw [one_mul, norm_innerSL_eq_self]
    obtain ⟨uq, huq_ae, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      hfq_B2 hD_B2 (hweak.mono (hB₂_sub.trans (hB₁_sub.trans hBO)))
    have hdim_q : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞) < ENNReal.ofReal q := by
      rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_natCast 3]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hq
    obtain ⟨C_m, -, hmor⟩ := TauCeti.W1p.exists_holderOnWith_preciseRepresentative
      (mu := volume) hdim_q
    have hthick : cthickening (2 * (R / 12)) (Metric.ball x (R / 24)) ⊆ (B₂ : Set _) := by
      rw [cthickening_ball (by positivity) (by positivity) x]
      exact closedBall_subset_ball (by linarith)
    have hhol_uq := hmor uq (K := Metric.ball x (R / 24)) (R := R / 12)
      (fun a ha b hb ↦ by
        rw [Metric.mem_ball] at ha hb
        linarith [dist_triangle a x b, dist_comm b x])
      hthick
    have hexp_eq : ((1 : ℝ≥0∞) - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞) /
        ENNReal.ofReal q).toNNReal = Real.toNNReal (1 - 3 / q) := by
      refine NNReal.eq ?_
      rw [ENNReal.coe_toNNReal_eq_toReal,
        ENNReal.toReal_sub_of_le (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hdim_q.le))
          (by simp),
        ENNReal.toReal_one, ENNReal.toReal_div, finrank_euclideanSpace_fin]
      simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ q), Real.coe_toNNReal _ hα_pos.le]
    rw [hexp_eq] at hhol_uq
    have hf_eq_uq : Set.EqOn (TauCeti.MeasureTheory.preciseRepresentative volume f)
        (TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value uq))
        (Metric.ball x (R / 24)) := fun y hy ↦
      TauCeti.MeasureTheory.preciseRepresentative_congr_ae_nhds
        (B₂.isOpen.mem_nhds (Metric.ball_subset_ball (by linarith) hy)) huq_ae.symm
    exact ⟨Metric.ball x (R / 24), Metric.ball_mem_nhds x (by positivity), _,
      fun a ha b hb ↦ by rw [hf_eq_uq ha, hf_eq_uq hb]; exact hhol_uq a ha b hb⟩
  refine ⟨fun x hx ↦ ?_, hae, hhol_pt⟩
  obtain ⟨T, hT, K, hK⟩ := hhol_pt x hx
  exact ((hK.continuousOn (Real.toNNReal_pos.2 hα_pos)).continuousAt hT).continuousWithinAt

/-! ### 3. Higher Regularity Bootstrap (`C^{k+2,\alpha}_{\mathrm{loc}}` and `C^\infty`) -/

private lemma poisson_higher_reg {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∀ k : ℕ, ∀ {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
      {u f : EuclideanSpace ℝ (Fin 3) → ℝ},
      ContDiffOn ℝ 2 u U → (∀ x ∈ U, -Δ u x = f x) → ContDiffOn ℝ k f U →
      (∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ k f) T) →
      ContDiffOn ℝ (k + 2) u U ∧
      ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ (k + 2) u) T := by
  intro k
  induction k with
  | zero =>
    intro U u f hu hΔ _ hf_hol
    refine ⟨hu, fun x hx ↦ ?_⟩
    refine TauCeti.PDE.exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_laplacian hα1 U.isOpen
      hu (fun y hy ↦ ?_) hx
    obtain ⟨T, hT, K, hK⟩ := hf_hol y hy
    rw [TauCeti.holderOnWith_iteratedFDeriv_zero_iff] at hK
    refine ⟨T ∩ U, Filter.inter_mem hT (U.isOpen.mem_nhds hy), K,
      HolderOnWith.of_dist_le fun a ha b hb ↦ ?_⟩
    have hae : Δ u a = -f a := neg_eq_iff_eq_neg.mp (hΔ a ha.2)
    have hbe : Δ u b = -f b := neg_eq_iff_eq_neg.mp (hΔ b hb.2)
    rw [hae, hbe, dist_neg_neg]
    exact hK.dist_le ha.1 hb.1
  | succ k ih =>
    intro U u f hu hΔ hf hf_hol
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have hloc (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ U) :
        ∃ r > 0, Metric.closedBall x r ⊆ (U : Set _) ∧
          ContDiffOn ℝ (k + 3) u (Metric.ball x r) ∧
          ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ (k + 3) u) T := by
      obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hx)
      let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
        ⟨Metric.ball x r, Metric.isOpen_ball⟩
      have hBU : B ≤ U := ball_subset_closedBall.trans hrU
      let d : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i y ↦ fderiv ℝ u y (b i)
      let df : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i y ↦ fderiv ℝ f y (b i)
      have hfd_u_cd : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen U.isOpen (by norm_num)
      have hd_cd1 (i : Fin 3) : ContDiffOn ℝ 1 (d i) U := hfd_u_cd.clm_apply contDiffOn_const
      have hfd_f_cd : ContDiffOn ℝ k (fderiv ℝ f) U := hf.fderiv_of_isOpen U.isOpen le_rfl
      have hdf_cd (i : Fin 3) : ContDiffOn ℝ k (df i) U := hfd_f_cd.clm_apply contDiffOn_const
      obtain ⟨uw, huw_ae, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
        (mu := volume) (Omega := B) (p := 2) U.isOpen (hu.of_le one_le_two)
        (isCompact_closedBall x r) ball_subset_closedBall hrU
      have hu_Δ : MemLp (Δ u) 2 (volume.restrict (B : Set _)) :=
        ((hu.continuousOn_laplacian U.isOpen).mono hrU).memLp_restrict_of_subset_isCompact
          (isCompact_closedBall x r) B.isOpen.measurableSet ball_subset_closedBall 2
      have hf_L2 : MemLp f 2 (volume.restrict (B : Set _)) :=
        (hf.continuousOn.mono hrU).memLp_restrict_of_subset_isCompact
          (isCompact_closedBall x r) B.isOpen.measurableSet ball_subset_closedBall 2
      have hu_weak : ∀ v : TauCeti.W1p0 volume B 2,
          TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 uw (v : TauCeti.W1p volume B 2) =
            ∫ y in (B : Set _), hf_L2.toLp f y *
              TauCeti.W1p.value (v : TauCeti.W1p volume B 2) y := by
        intro v
        rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
          (hu.mono hBU) huw_ae hu_Δ v]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem B.isOpen.measurableSet, hf_L2.coeFn_toLp] with y hy hfy
        rw [hfy, hΔ y (hBU hy)]
      have hdf_hol (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ (B : Set _)) :
          ∃ T ∈ 𝓝 y, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ k (df i)) T := by
        obtain ⟨T, hT, K, hK⟩ := hf_hol y (hBU hy)
        rw [TauCeti.holderOnWith_iteratedFDeriv_succ_iff] at hK
        let L : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (b i)
        have hcomp : ∀ z ∈ (B : Set _),
            iteratedFDeriv ℝ k (df i) z =
              L.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ f) z) := fun z hz ↦
          L.iteratedFDeriv_comp_left ((hfd_f_cd.contDiffAt (U.isOpen.mem_nhds (hBU hz)))) le_rfl
        refine ⟨T ∩ (B : Set _), Filter.inter_mem hT (B.isOpen.mem_nhds hy), ‖L‖₊ * K,
          HolderOnWith.of_dist_le fun a ha c hc ↦ ?_⟩
        rw [hcomp a ha.2, hcomp c hc.2, dist_eq_norm]
        have hsub : L.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ f) a) -
            L.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ f) c) =
            L.compContinuousMultilinearMap
              (iteratedFDeriv ℝ k (fderiv ℝ f) a - iteratedFDeriv ℝ k (fderiv ℝ f) c) := by
          ext m; simp [map_sub]
        rw [hsub]
        have hnorm_le : ‖L.compContinuousMultilinearMap
            (iteratedFDeriv ℝ k (fderiv ℝ f) a - iteratedFDeriv ℝ k (fderiv ℝ f) c)‖ ≤
            ‖L‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) a - iteratedFDeriv ℝ k (fderiv ℝ f) c‖ :=
          ContinuousMultilinearMap.opNorm_le_bound
            (mul_nonneg (norm_nonneg L) (norm_nonneg _)) fun m ↦ by
            have h1 := L.le_opNorm
              ((iteratedFDeriv ℝ k (fderiv ℝ f) a - iteratedFDeriv ℝ k (fderiv ℝ f) c) m)
            have h2 := (iteratedFDeriv ℝ k (fderiv ℝ f) a -
              iteratedFDeriv ℝ k (fderiv ℝ f) c).le_opNorm m
            calc ‖L ((iteratedFDeriv ℝ k (fderiv ℝ f) a -
                    iteratedFDeriv ℝ k (fderiv ℝ f) c) m)‖
                ≤ ‖L‖ * ‖(iteratedFDeriv ℝ k (fderiv ℝ f) a -
                    iteratedFDeriv ℝ k (fderiv ℝ f) c) m‖ := h1
              _ ≤ ‖L‖ * (‖iteratedFDeriv ℝ k (fderiv ℝ f) a -
                    iteratedFDeriv ℝ k (fderiv ℝ f) c‖ * ∏ j, ‖m j‖) :=
                  mul_le_mul_of_nonneg_left h2 (norm_nonneg L)
              _ = (‖L‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) a -
                    iteratedFDeriv ℝ k (fderiv ℝ f) c‖) * ∏ j, ‖m j‖ := by ring
        calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ f) a -
                iteratedFDeriv ℝ k (fderiv ℝ f) c)‖
            ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) a - iteratedFDeriv ℝ k (fderiv ℝ f) c‖ :=
              hnorm_le
          _ ≤ ‖L‖ * (K * dist a c ^ (α : ℝ)) := by
              have hdist := hK.dist_le ha.1 hc.1
              rw [dist_eq_norm] at hdist
              exact mul_le_mul_of_nonneg_left hdist (norm_nonneg L)
          _ = ((‖L‖₊ * K : ℝ≥0) : ℝ) * dist a c ^ (α : ℝ) := by push_cast; ring
      have hd_reg (i : Fin 3) : ContDiffOn ℝ (k + 2) (d i) B ∧
          ∀ y ∈ B, ∃ T ∈ 𝓝 y, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ (k + 2) (d i)) T := by
        obtain ⟨dw, hdw_ae, -⟩ :=
          TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
            (mu := volume) (Omega := B) (p := 2) U.isOpen (hd_cd1 i)
            (isCompact_closedBall x r) ball_subset_closedBall hrU
        have hdf_L2 : MemLp (df i) 2 (volume.restrict (B : Set _)) :=
          ((hdf_cd i).continuousOn.mono hrU).memLp_restrict_of_subset_isCompact
            (isCompact_closedBall x r) B.isOpen.measurableSet ball_subset_closedBall 2
        have hdw_weak : TauCeti.HasWeakLineDerivOn volume B
            (TauCeti.W1p.value uw) (TauCeti.W1p.value dw) (b i) := by
          have hcl : TauCeti.HasWeakLineDerivOn volume B u (d i) (b i) :=
            TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
              ((hu.continuousOn.mono hBU).locallyIntegrableOn B.isOpen.measurableSet)
              (((hd_cd1 i).continuousOn.mono hBU).locallyIntegrableOn B.isOpen.measurableSet)
              fun y hy ↦ (((hu.contDiffAt (U.isOpen.mem_nhds (hBU hy))).differentiableAt
                (by norm_num)).hasFDerivAt.hasLineDerivAt (b i))
          exact (hcl.congr_ae huw_ae.symm).congr_ae_deriv hdw_ae.symm
        have hdf_weak : TauCeti.HasWeakLineDerivOn volume B
            (hf_L2.toLp f : EuclideanSpace ℝ (Fin 3) → ℝ)
            (hdf_L2.toLp (df i) : EuclideanSpace ℝ (Fin 3) → ℝ) (b i) := by
          have hcl : TauCeti.HasWeakLineDerivOn volume B f (df i) (b i) :=
            TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
              ((hf.continuousOn.mono hBU).locallyIntegrableOn B.isOpen.measurableSet)
              (((hdf_cd i).continuousOn.mono hBU).locallyIntegrableOn B.isOpen.measurableSet)
              fun y hy ↦ (((hf.contDiffAt (U.isOpen.mem_nhds (hBU hy))).differentiableAt
                (by norm_num)).hasFDerivAt.hasLineDerivAt (b i))
          exact (hcl.congr_ae hf_L2.coeFn_toLp.symm).congr_ae_deriv hdf_L2.coeFn_toLp.symm
        have hdw_sol : ∀ v : TauCeti.W1p0 volume B 2,
            TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 dw (v : TauCeti.W1p volume B 2) =
              ∫ y in (B : Set _), df i y * TauCeti.W1p.value (v : TauCeti.W1p volume B 2) y := by
          intro v
          rw [TauCeti.PDE.energyFormH1_eq_setIntegral_of_hasWeakLineDerivOn hu_weak hdw_weak
            hdf_weak v]
          refine integral_congr_ae ?_
          filter_upwards [hdf_L2.coeFn_toLp] with y hy
          rw [hy]
        have hdf_hol0 : ∀ y ∈ (B : Set _), ∃ T ∈ 𝓝 y, ∃ K : ℝ≥0, HolderOnWith K α (df i) T := by
          intro y hy
          cases k with
          | zero =>
            obtain ⟨T, hT, K, hK⟩ := hdf_hol i y hy
            exact ⟨T, hT, K, TauCeti.holderOnWith_iteratedFDeriv_zero_iff.1 hK⟩
          | succ m =>
            obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.1 (B.isOpen.mem_nhds hy)
            have hconv : Convex ℝ (Metric.ball y δ) := convex_ball y δ
            have hcd1 : ContDiffOn ℝ 1 (df i) (Metric.ball y δ) :=
              (hdf_cd i).mono (hδB.trans hBU) |>.of_le (by norm_cast; omega)
            have hcb : Metric.closedBall y (δ / 2) ⊆ (B : Set _) :=
              (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδB
            obtain ⟨M, hM⟩ := (isCompact_closedBall y (δ / 2)).exists_bound_of_continuousOn
              ((hdf_cd i).continuousOn.mono (hcb.trans hBU))
            have hder_c : ContinuousOn (iteratedFDeriv ℝ 1 (df i)) (Metric.ball y δ) :=
              ContinuousOn.continuousOn_iteratedFDeriv hcd1 isOpen_ball le_rfl
            obtain ⟨L, hL⟩ := (isCompact_closedBall y (δ / 2)).exists_bound_of_continuousOn
              (hder_c.mono (Metric.closedBall_subset_ball (half_lt_self hδ)))
            have hM0 : 0 ≤ M :=
              (norm_nonneg _).trans (hM y (Metric.mem_closedBall_self (by positivity)))
            have hL0 : 0 ≤ L :=
              (norm_nonneg _).trans (hL y (Metric.mem_closedBall_self (by positivity)))
            have hlt : ContDiffOn ℝ 1 (df i) (Metric.ball y (δ / 2)) :=
              hcd1.mono (Metric.ball_subset_ball (half_le_self hδ.le))
            have hhol := hlt.holderOnWith_iteratedFDeriv_of_lt (k := 1) (j := 0) isOpen_ball
              (convex_ball y (δ / 2)) zero_lt_one hα1.le (M := M.toNNReal) (L := L.toNNReal)
              (fun z hz ↦ by
                rw [norm_iteratedFDeriv_zero, Real.coe_toNNReal _ hM0]
                exact hM z (ball_subset_closedBall hz))
              (fun z hz ↦ by
                rw [Real.coe_toNNReal _ hL0]
                exact hL z (ball_subset_closedBall hz))
            rw [TauCeti.holderOnWith_iteratedFDeriv_zero_iff] at hhol
            exact ⟨Metric.ball y (δ / 2), Metric.ball_mem_nhds y (half_pos hδ), _, hhol⟩
        obtain ⟨gi, hgi_cd, hgi_ae, hgi_Δ⟩ :=
          TauCeti.PDE.exists_contDiffOn_two_ae_eq_and_neg_laplacian_eq_of_locally_holderOnWith
            hα hα1 hdf_L2 hdf_hol0 hdw_sol
        have heq_di : Set.EqOn (d i) gi B :=
          Measure.eqOn_open_of_ae_eq (hdw_ae.symm.trans hgi_ae) B.isOpen
            ((hd_cd1 i).continuousOn.mono hBU) hgi_cd.continuousOn
        have hdi_cd2 : ContDiffOn ℝ 2 (d i) B := hgi_cd.congr heq_di
        have hdi_Δ : ∀ y ∈ B, -Δ (d i) y = df i y := fun y hy ↦ by
          have hev : d i =ᶠ[𝓝 y] gi :=
            Filter.eventually_of_mem (B.isOpen.mem_nhds hy) fun z hz ↦ heq_di hz
          rw [(laplacian_congr_nhds hev).self_of_nhds]
          exact hgi_Δ y hy
        exact ih hdi_cd2 hdi_Δ ((hdf_cd i).mono hBU) (hdf_hol i)
      let Φ : Fin 3 → ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun i ↦
        ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (innerSL ℝ (b i))
      have hfd_u_eq : fderiv ℝ u = fun y ↦ ∑ i : Fin 3, Φ i (d i y) := by
        ext y v
        simp only [FunLike.coe_sum, Finset.sum_apply]
        calc fderiv ℝ u y v
            = fderiv ℝ u y (∑ i : Fin 3, ⟪b i, v⟫_ℝ • b i) := by
              congr 1; exact (b.sum_repr' v).symm
          _ = ∑ i : Fin 3, ⟪b i, v⟫_ℝ * fderiv ℝ u y (b i) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, smul_eq_mul]
          _ = ∑ i : Fin 3, (Φ i (d i y)) v := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [Φ, d, smul_eq_mul]
      have hfd_B : ContDiffOn ℝ (k + 2) (fderiv ℝ u) B := by
        rw [hfd_u_eq]
        exact ContDiffOn.sum fun i _ ↦
          (Φ i).contDiff.contDiffOn.comp (hd_reg i).1 (Set.mapsTo_univ _ _)
      have hu_B : ContDiffOn ℝ (k + 3) u B := by
        rw [show (k : WithTop ℕ∞) + 3 = ((k + 2 : ℕ) : WithTop ℕ∞) + 1 by push_cast; ring,
          contDiffOn_succ_iff_fderiv_of_isOpen B.isOpen]
        exact ⟨(hu.of_le one_le_two).mono hBU |>.differentiableOn one_ne_zero, by simp, hfd_B⟩
      have hT_hol : ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ (k + 3) u) T := by
        choose T_i hT_i K_i hK_i using fun i : Fin 3 ↦ (hd_reg i).2 x (Metric.mem_ball_self hr)
        let T := (B : Set _) ∩ (T_i 0 ∩ (T_i 1 ∩ T_i 2))
        have hT_nhds : T ∈ 𝓝 x := Filter.inter_mem (B.isOpen.mem_nhds (Metric.mem_ball_self hr))
          (Filter.inter_mem (hT_i 0) (Filter.inter_mem (hT_i 1) (hT_i 2)))
        let K_sum : ℝ≥0 :=
          ‖Φ 0‖₊ * K_i 0 + ‖Φ 1‖₊ * K_i 1 + ‖Φ 2‖₊ * K_i 2
        have hcd_term (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ (B : Set _)) :
            ContDiffAt ℝ (k + 2) (fun z ↦ Φ i (d i z)) y :=
          (Φ i).contDiff.contDiffAt.comp y ((hd_reg i).1.contDiffAt (B.isOpen.mem_nhds hy))
        have hterm_eq (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ (B : Set _)) :
            iteratedFDeriv ℝ (k + 2) (fun z ↦ Φ i (d i z)) y =
              (Φ i).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d i) y) :=
          (Φ i).iteratedFDeriv_comp_left ((hd_reg i).1.contDiffAt (B.isOpen.mem_nhds hy)) le_rfl
        have hfd_sum_eq (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ (B : Set _)) :
            iteratedFDeriv ℝ (k + 2) (fderiv ℝ u) y =
              ∑ i : Fin 3,
                (Φ i).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d i) y) := by
          rw [hfd_u_eq]
          simp_rw [Fin.sum_univ_three]
          have h0 := hcd_term 0 y hy
          have h1 := hcd_term 1 y hy
          have h2 := hcd_term 2 y hy
          rw [fun_iteratedFDeriv_add_apply (h0.add h1) h2, fun_iteratedFDeriv_add_apply h0 h1,
            hterm_eq 0 y hy, hterm_eq 1 y hy, hterm_eq 2 y hy]
        have hhol_fd : HolderOnWith K_sum α (iteratedFDeriv ℝ (k + 2) (fderiv ℝ u)) T := by
          refine HolderOnWith.of_dist_le fun a ha c hc ↦ ?_
          rw [hfd_sum_eq a ha.1, hfd_sum_eq c hc.1, dist_eq_norm, ← Finset.sum_sub_distrib,
            Fin.sum_univ_three]
          have hterm_le (i : Fin 3) (hai : a ∈ T_i i) (hci : c ∈ T_i i) :
              ‖(Φ i).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d i) a) -
                (Φ i).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d i) c)‖ ≤
                ‖Φ i‖ * ((K_i i : ℝ) * dist a c ^ (α : ℝ)) := by
            have hsub : (Φ i).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d i) a) -
                (Φ i).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d i) c) =
                (Φ i).compContinuousMultilinearMap
                  (iteratedFDeriv ℝ (k + 2) (d i) a - iteratedFDeriv ℝ (k + 2) (d i) c) := by
              ext m; simp [map_sub]
            rw [hsub]
            have hn : ‖(Φ i).compContinuousMultilinearMap
                (iteratedFDeriv ℝ (k + 2) (d i) a - iteratedFDeriv ℝ (k + 2) (d i) c)‖ ≤
                ‖Φ i‖ * ‖iteratedFDeriv ℝ (k + 2) (d i) a - iteratedFDeriv ℝ (k + 2) (d i) c‖ :=
              ContinuousMultilinearMap.opNorm_le_bound
                (mul_nonneg (norm_nonneg (Φ i)) (norm_nonneg _)) fun m ↦ by
                have h1 := (Φ i).le_opNorm
                  ((iteratedFDeriv ℝ (k + 2) (d i) a - iteratedFDeriv ℝ (k + 2) (d i) c) m)
                have h2 := (iteratedFDeriv ℝ (k + 2) (d i) a -
                  iteratedFDeriv ℝ (k + 2) (d i) c).le_opNorm m
                calc ‖(Φ i) ((iteratedFDeriv ℝ (k + 2) (d i) a -
                        iteratedFDeriv ℝ (k + 2) (d i) c) m)‖
                    ≤ ‖Φ i‖ * ‖(iteratedFDeriv ℝ (k + 2) (d i) a -
                        iteratedFDeriv ℝ (k + 2) (d i) c) m‖ := h1
                  _ ≤ ‖Φ i‖ * (‖iteratedFDeriv ℝ (k + 2) (d i) a -
                        iteratedFDeriv ℝ (k + 2) (d i) c‖ * ∏ j, ‖m j‖) :=
                      mul_le_mul_of_nonneg_left h2 (norm_nonneg (Φ i))
                  _ = (‖Φ i‖ * ‖iteratedFDeriv ℝ (k + 2) (d i) a -
                        iteratedFDeriv ℝ (k + 2) (d i) c‖) * ∏ j, ‖m j‖ := by ring
            have hd := (hK_i i).dist_le hai hci
            rw [dist_eq_norm] at hd
            exact hn.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg (Φ i)))
          have h0 := hterm_le 0 ha.2.1 hc.2.1
          have h1 := hterm_le 1 ha.2.2.1 hc.2.2.1
          have h2 := hterm_le 2 ha.2.2.2 hc.2.2.2
          have htri := norm_add_le
            ((Φ 0).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 0) a) -
              (Φ 0).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 0) c) +
              ((Φ 1).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 1) a) -
              (Φ 1).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 1) c)))
            ((Φ 2).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 2) a) -
              (Φ 2).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 2) c))
          have htri' := norm_add_le
            ((Φ 0).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 0) a) -
              (Φ 0).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 0) c))
            ((Φ 1).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 1) a) -
              (Φ 1).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 1) c))
          have hK_coe : (K_sum : ℝ) =
              ‖Φ 0‖ * (K_i 0 : ℝ) + ‖Φ 1‖ * (K_i 1 : ℝ) + ‖Φ 2‖ * (K_i 2 : ℝ) := by
            dsimp only [K_sum]; push_cast; rfl
          calc ‖((Φ 0).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 0) a) -
                  (Φ 0).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 0) c) +
                  ((Φ 1).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 1) a) -
                  (Φ 1).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 1) c))) +
                  ((Φ 2).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 2) a) -
                  (Φ 2).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 2) c))‖
              ≤ ‖(Φ 0).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 0) a) -
                    (Φ 0).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 0) c) +
                    ((Φ 1).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 1) a) -
                    (Φ 1).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 1) c))‖ +
                  ‖(Φ 2).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 2) a) -
                    (Φ 2).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 2) c)‖ := htri
            _ ≤ (‖(Φ 0).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 0) a) -
                    (Φ 0).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 0) c)‖ +
                  ‖(Φ 1).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 1) a) -
                    (Φ 1).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 1) c)‖) +
                  ‖(Φ 2).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 2) a) -
                    (Φ 2).compContinuousMultilinearMap (iteratedFDeriv ℝ (k + 2) (d 2) c)‖ :=
                  add_le_add htri' le_rfl
            _ ≤ (‖Φ 0‖ * ((K_i 0 : ℝ) * dist a c ^ (α : ℝ)) +
                  ‖Φ 1‖ * ((K_i 1 : ℝ) * dist a c ^ (α : ℝ))) +
                  ‖Φ 2‖ * ((K_i 2 : ℝ) * dist a c ^ (α : ℝ)) :=
                  add_le_add (add_le_add h0 h1) h2
            _ = (K_sum : ℝ) * dist a c ^ (α : ℝ) := by rw [hK_coe]; ring
        exact ⟨T, hT_nhds, K_sum, TauCeti.holderOnWith_iteratedFDeriv_succ_iff.2 hhol_fd⟩
      exact ⟨r, hr, hrU, hu_B, hT_hol⟩
    refine ⟨U.isOpen.contDiffOn_iff.2 fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨r, hr, -, hu_B, -⟩ := hloc x hx
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) + 2 = (k : WithTop ℕ∞) + 3 by push_cast; ring]
      exact hu_B.contDiffAt (Metric.ball_mem_nhds x hr)
    · obtain ⟨_, _, _, _, hT⟩ := hloc x hx
      exact hT

/-- Constant-coefficient Schauder regularity: if `A` is a constant uniformly elliptic `3 × 3`
matrix (`lam ‖ξ‖² ≤ ξᵀ A ξ ≤ Λ ‖ξ‖²`), `u ∈ C²(U)` solves `-div(A ∇u) = f` pointwise on open `U`,
and `f ∈ C^{k,α}_loc(U)` (`0 < α < 1`), then `u ∈ C^{k+2,α}_loc(U)`. -/
theorem const_elliptic_higher_reg {A : Matrix (Fin 3) (Fin 3) ℝ} {lam Lam α : ℝ}
    (hlam : 0 < lam) (hlo : ∀ ξ : EuclideanSpace ℝ (Fin 3), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hhi : ∀ ξ : EuclideanSpace ℝ (Fin 3), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (hα : 0 < α) (hα1 : α < 1) (k : ℕ)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {u f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiffOn ℝ 2 u U)
    (hsol : ∀ x ∈ U, -TauCeti.PDE.divMatrixGradient (fun _ ↦ A) u x = f x)
    (hf : ContDiffOn ℝ k f U)
    (hf_hol : ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal α) (iteratedFDeriv ℝ k f) T) :
    ContDiffOn ℝ (k + 2) u U ∧
    ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal α) (iteratedFDeriv ℝ (k + 2) u) T := by
  obtain ⟨e, _, _, hΔ_eq⟩ :=
    TauCeti.PDE.exists_continuousLinearEquiv_laplacian_comp_eq (F := ℝ) hlam hlo hhi
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨e ⁻¹' (U : Set _), U.isOpen.preimage e.continuous⟩
  let v : EuclideanSpace ℝ (Fin 3) → ℝ := u ∘ e
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := f ∘ e
  have hv_cd2 : ContDiffOn ℝ 2 v V :=
    hu.comp (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).contDiff.contDiffOn
      (Set.mapsTo_preimage _ _)
  have hg_cd : ContDiffOn ℝ k g V :=
    hf.comp (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).contDiff.contDiffOn
      (Set.mapsTo_preimage _ _)
  have hv_sol : ∀ y ∈ V, -Δ v y = g y := fun y hy ↦ by
    have hcdAt : ContDiffAt ℝ 2 u (e y) := hu.contDiffAt (U.isOpen.mem_nhds hy)
    have hfd2 : DifferentiableAt ℝ (fderiv ℝ u) (e y) :=
      ((hu.fderiv_of_isOpen U.isOpen (by norm_num)).differentiableOn one_ne_zero).differentiableAt
        (U.isOpen.mem_nhds hy)
    have hterm_eq (i j : Fin 3) :
        fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.basisFun (Fin 3) ℝ i)) (e y)
          (EuclideanSpace.basisFun (Fin 3) ℝ j) =
        fderiv ℝ (fderiv ℝ u) (e y) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.basisFun (Fin 3) ℝ i)).hasFDerivAt.comp (e y) hfd2.hasFDerivAt).fderiv
      have hcomp_app := congrArg (fun L ↦ L (EuclideanSpace.basisFun (Fin 3) ℝ j)) hcomp
      simpa only [ContinuousLinearMap.coe_comp, Function.comp_def, ContinuousLinearMap.apply_apply,
        EuclideanSpace.basisFun_apply] using hcomp_app
    rw [hΔ_eq u y hcdAt, ← show TauCeti.PDE.divMatrixGradient (fun _ ↦ A) u (e y) =
        ∑ i, ∑ j, A i j •
          fderiv ℝ (fderiv ℝ u) (e y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) by
      rw [TauCeti.PDE.divMatrixGradient_eq_sum_fderiv_fderiv_apply hu hy]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hterm_eq j i, smul_eq_mul]]
    exact hsol (e y) hy
  have hg_hol : ∀ y ∈ V, ∃ T ∈ 𝓝 y, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal α) (iteratedFDeriv ℝ k g) T := by
    intro y hy
    obtain ⟨T, hT, K, hK⟩ := hf_hol (e y) hy
    have he_map : (fun z ↦ (e.symm : _ →L[ℝ] _) z) = e.symm := rfl
    have hinv : g ∘ e.symm = f := funext fun z ↦ by simp [g]
    have hcomp := (e.symm : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      |>.holderOnWith_iteratedFDeriv_of_comp_right (f := g) (s := e ⁻¹' T) (i := k)
        (by simpa [hinv, Set.preimage_preimage] using hK)
    exact ⟨e ⁻¹' T, e.continuous.continuousAt.preimage_mem_nhds hT, _, hcomp⟩
  obtain ⟨hv_reg, hv_hol⟩ := poisson_higher_reg (Real.toNNReal_pos.2 hα)
    (by rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hα.le, NNReal.coe_one]) k hv_cd2 hv_sol
    hg_cd hg_hol
  have hu_eq : v ∘ e.symm = u := funext fun x ↦ by simp [v]
  have hu_reg : ContDiffOn ℝ (k + 2) u U := by
    rw [← hu_eq]
    have he_cd : ContDiffOn ℝ (k + 2)
        (e.symm : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) U :=
      (e.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).contDiff.contDiffOn
    exact hv_reg.comp he_cd fun x hx ↦ by simpa [V] using hx
  refine ⟨hu_reg, fun x hx ↦ ?_⟩
  obtain ⟨T, hT, K, hK⟩ := hv_hol (e.symm x) (by simpa [V] using hx)
  have hcomp := e.holderOnWith_iteratedFDeriv_of_comp_right (f := u) (s := e.symm ⁻¹' T)
    (i := k + 2) (by simpa [Set.preimage_preimage] using hK)
  exact ⟨e.symm ⁻¹' T, e.symm.continuous.continuousAt.preimage_mem_nhds hT, _, hcomp⟩

/-- Any function `ContDiffOn ℝ ∞ f U` satisfies local `(1 / 2)`-Hölder regularity of
`iteratedFDeriv ℝ k f` for every finite `k : ℕ`. -/
theorem locallyHolder_iteratedFDeriv_of_contDiffOn_infty
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    ContDiffOn ℝ k f U ∧
    ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal (1 / 2)) (iteratedFDeriv ℝ k f) T := by
  refine ⟨hf.of_le (WithTop.coe_le_coe.2 le_top), fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  have hk1 : ContDiffOn ℝ (k + 1) f U := hf.of_le (WithTop.coe_le_coe.2 le_top)
  have hc0 : ContinuousOn (iteratedFDeriv ℝ k f) U :=
    ContinuousOn.continuousOn_iteratedFDeriv (hk1.of_le (by norm_cast; omega)) hU le_rfl
  have hc1 : ContinuousOn (iteratedFDeriv ℝ (k + 1) f) U :=
    ContinuousOn.continuousOn_iteratedFDeriv hk1 hU le_rfl
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (hc0.mono hrU)
  obtain ⟨L, hL⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (hc1.mono hrU)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (Metric.mem_closedBall_self hr.le))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL x (Metric.mem_closedBall_self hr.le))
  have hlt : ContDiffOn ℝ (k + 1) f (Metric.ball x r) := hk1.mono (ball_subset_closedBall.trans hrU)
  have hhol := hlt.holderOnWith_iteratedFDeriv_of_lt (k := k + 1) (j := k) isOpen_ball
    (convex_ball x r) (Nat.lt_succ_self k) (α := Real.toNNReal (1 / 2))
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by norm_num), NNReal.coe_one]; norm_num)
    (M := M.toNNReal) (L := L.toNNReal)
    (fun z hz ↦ by rw [Real.coe_toNNReal _ hM0]; exact hM z (ball_subset_closedBall hz))
    (fun z hz ↦ by rw [Real.coe_toNNReal _ hL0]; exact hL z (ball_subset_closedBall hz))
  exact ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, _, hhol⟩

/-! ### 4. Smooth Periodic Functions Lift to $H^2(\mathbb{T}^3)$ with Classical Derivatives -/

private lemma complex_mFourierCoeff_ofReal_pr (f : T3 → ℝ) (hf : Integrable f) (n : Fin 3 → ℤ) :
    mFourierCoeff (fun z ↦ (f z : ℂ)) n =
      ((torusCosCoeff f n : ℝ) : ℂ) + ((torusSinCoeff f n : ℝ) : ℂ) * I := by
  have hint (g : T3 → ℝ) (hg : Continuous g) (hb : ∀ z, |g z| ≤ 1) :=
    hf.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hb)
  have h1 := hint _ (by fun_prop) fun z ↦
    (Complex.abs_re_le_norm (mFourier (-n) z)).trans_eq (norm_mFourier_apply _ z)
  have h2 := hint _ (by fun_prop) fun z ↦
    (Complex.abs_im_le_norm (mFourier (-n) z)).trans_eq (norm_mFourier_apply _ z)
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, torusCosCoeff_def, torusSinCoeff_def,
    show (fun z : T3 ↦ mFourier (-n) z • ((f z : ℝ) : ℂ)) = fun z ↦
      Complex.ofRealCLM ((mFourier (-n) z).re * f z) +
        Complex.ofRealCLM ((mFourier (-n) z).im * f z) * I from
      funext fun _ ↦ Complex.ext (by simp [smul_eq_mul]) (by simp [smul_eq_mul]),
    integral_add (Complex.ofRealCLM.integrable_comp h1)
      ((Complex.ofRealCLM.integrable_comp h2).mul_const I),
    integral_mul_const, Complex.ofRealCLM.integral_comp_comm h1,
    Complex.ofRealCLM.integral_comp_comm h2]
  simp [smul_eq_mul]

private lemma toTorus_surjective_pr (z : T3) : ∃ x : EuclideanSpace ℝ (Fin 3), toTorus x = z := by
  obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  exact ⟨(2 * Real.pi) • WithLp.toLp 2 y, funext fun i ↦ by simp [toTorus_apply, mul_comm]⟩

/-- Any `f : C(T3, ℝ)` whose periodic lift `liftTorus f` is `C^∞` defines `fH2 : H2Torus` and
`df : Fin 3 → C(T3, ℝ)` whose lifts equal the classical directional derivatives `∂_j(liftTorus f)`
and whose `partialDeriv j` equals `df j` almost everywhere on `𝕋³`. -/
theorem smooth_torus_cont_to_H2 (f : C(T3, ℝ)) (hf : ContDiff ℝ ∞ (liftTorus f)) :
    ∃ (fH2 : H2Torus) (df : Fin 3 → C(T3, ℝ)),
      (fH2.val : T3 → ℝ) =ᵐ[torusMeasure] f ∧
      (∀ j : Fin 3, liftTorus (df j) =
        fun x ↦ fderiv ℝ (liftTorus f) x (EuclideanSpace.single j (1 : ℝ))) ∧
      (∀ j : Fin 3, ContDiff ℝ ∞ (liftTorus (df j))) ∧
      ∀ j : Fin 3, ((partialDeriv j fH2).val : T3 → ℝ) =ᵐ[torusMeasure] df j := by
  have hf_per : ∀ x : EuclideanSpace ℝ (Fin 3), ∀ m : Fin 3 → ℤ,
      liftTorus f (x + latticeShift m) = liftTorus f x := fun x m ↦ liftTorus_periodic f x m
  have hdf_ex (j : Fin 3) : ∃ g : T3 → ℝ, Continuous g ∧ ∀ y : Fin 3 → ℝ,
      g (fun i ↦ (y i : UnitAddCircle)) =
        fderiv ℝ (liftTorus f) ((2 * Real.pi) • WithLp.toLp 2 y)
          (EuclideanSpace.single j (1 : ℝ)) := by
    refine TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq ?_ ?_
    · exact ((hf.fderiv_right (m := 1) (by simp)).continuous.clm_apply continuous_const).comp
        ((continuous_const_smul _).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous)
    · intro m y
      change fderiv ℝ (liftTorus f) ((2 * Real.pi) • WithLp.toLp 2 (y + fun i ↦ (m i : ℝ)))
          (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ (liftTorus f) ((2 * Real.pi) • WithLp.toLp 2 y)
          (EuclideanSpace.single j (1 : ℝ))
      have hsh : (2 * Real.pi) • WithLp.toLp 2 (y + fun i ↦ (m i : ℝ)) =
          (2 * Real.pi) • WithLp.toLp 2 y + latticeShift m := by
        ext i; simp [latticeShift_apply]
      rw [hsh]
      have hfd : HasFDerivAt (fun x ↦ liftTorus f (x + latticeShift m))
          (fderiv ℝ (liftTorus f) ((2 * Real.pi) • WithLp.toLp 2 y + latticeShift m))
          ((2 * Real.pi) • WithLp.toLp 2 y) :=
        ((hf.differentiable (by simp) _).hasFDerivAt.comp _
          ((hasFDerivAt_id _).add_const (latticeShift m))).congr_fderiv (by ext; simp)
      have hfe : (fun x ↦ liftTorus f (x + latticeShift m)) = liftTorus f :=
        funext fun x ↦ hf_per x m
      rw [← hfd.fderiv, hfe]
  let df : Fin 3 → C(T3, ℝ) := fun j ↦ ⟨(hdf_ex j).choose, (hdf_ex j).choose_spec.1⟩
  have hdf_eq (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
      liftTorus (df j) x = fderiv ℝ (liftTorus f) x (EuclideanSpace.single j (1 : ℝ)) := by
    have hxeq : (2 * Real.pi) • WithLp.toLp 2 (fun i ↦ x i / (2 * Real.pi)) = x := by
      ext i; simp [mul_div_cancel₀ _ twoPi_pos_pr.ne']
    simpa only [df, ContinuousMap.coe_mk, liftTorus_apply, toTorus_def, hxeq] using
      (hdf_ex j).choose_spec.2 (fun i ↦ x i / (2 * Real.pi))
  have hdf_cd (j : Fin 3) : ContDiff ℝ ∞ (liftTorus (df j)) := by
    rw [show liftTorus (df j) = fun x ↦
        fderiv ℝ (liftTorus f) x (EuclideanSpace.single j (1 : ℝ)) from funext (hdf_eq j)]
    exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let fMem : MemLp (f : T3 → ℝ) 2 torusMeasure :=
    f.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  let fL2 : L2Torus := fMem.toLp (f : T3 → ℝ)
  have hcd_C : ContDiff ℝ 4
      fun y : Fin 3 → ℝ ↦ ((f fun i ↦ (y i : UnitAddCircle) : ℝ) : ℂ) := by
    have hcomp : (fun y : Fin 3 → ℝ ↦ ((f fun i ↦ (y i : UnitAddCircle) : ℝ) : ℂ)) =
        fun y ↦ ((liftTorus f ((2 * Real.pi) • WithLp.toLp 2 y) : ℝ) : ℂ) := by
      funext y; congr 1; rw [liftTorus_apply]; congr 1; funext i
      rw [toTorus_apply]
      change (y i : UnitAddCircle) = ((2 * Real.pi * y i / (2 * Real.pi) : ℝ) : UnitAddCircle)
      rw [mul_div_cancel_left₀ _ twoPi_pos_pr.ne']
    rw [hcomp]
    have hf4 : ContDiff ℝ ((4 : ℕ∞) : WithTop ℕ∞) (liftTorus f) :=
      hf.of_le (WithTop.coe_le_coe.2 le_top)
    exact Complex.ofRealCLM.contDiff.comp (hf4.comp
      ((2 * Real.pi) •
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
      ).contDiff)
  obtain ⟨C, hC⟩ := TauCeti.UnitAddTorus.exists_pow_mul_norm_mFourierCoeff_le
    (f := fun z : T3 ↦ (f z : ℂ)) (k := 4) hcd_C
  have hf_sob : MemPeriodicSobolev (2 * Real.pi) 2 fL2 := by
    rw [memPeriodicSobolev_iff]
    refine Summable.of_norm_bounded_eventually
      ((PaperLib.UnitAddTorus.summable_inv_one_add_periodicFreqSq_pow (d := 3) (m := 2)
        (by norm_num) twoPi_pos_pr).mul_left ((4 : ℝ) ^ 4 * C ^ 2)) ?_
    filter_upwards [(Set.finite_singleton (0 : Fin 3 → ℤ)).compl_mem_cofinite] with k hk
    have hnorm_ge1 : (1 : ℝ) ≤ ‖k‖ := let ⟨i, hi⟩ := not_forall.1 fun h ↦ hk (funext h)
      (by exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ |(k i : ℝ)|).trans (norm_le_pi_norm k i)
    have hfreq_le : periodicFreqSq (2 * Real.pi) k ≤ 3 * ‖k‖ ^ 2 := by
      rw [periodicFreqSq_def]
      calc ∑ i : Fin 3, (2 * Real.pi * (k i : ℝ) / (2 * Real.pi)) ^ 2
          = ∑ i : Fin 3, |(k i : ℝ)| ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_cancel_left₀ _ twoPi_pos_pr.ne', sq_abs]
        _ ≤ ∑ _i : Fin 3, ‖k‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm k i) 2
        _ = 3 * ‖k‖ ^ 2 := by simp
    have hpow_le : (1 + periodicFreqSq (2 * Real.pi) k) ^ 4 ≤ (4 : ℝ) ^ 4 * (‖k‖ ^ 4) ^ 2 := by
      have hk2 : 1 ≤ ‖k‖ ^ 2 := one_le_pow₀ hnorm_ge1 (n := 2)
      have hbase : 1 + periodicFreqSq (2 * Real.pi) k ≤ 4 * ‖k‖ ^ 2 := by linarith
      exact (pow_le_pow_left₀ (by linarith [periodicFreqSq_nonneg (2 * Real.pi) k]) hbase 4
        ).trans_eq (by rw [mul_pow, ← pow_mul, show 2 * 4 = 4 * 2 by ring, pow_mul])
    have hcoe := (ae_periodicBoxMeasure_iff twoPi_pos_pr).1 fMem.coeFn_toLp
    have hcoeff_sq : torusCosCoeff fL2 k ^ 2 + torusSinCoeff fL2 k ^ 2 =
        ‖mFourierCoeff (fun z : T3 ↦ (f z : ℂ)) k‖ ^ 2 := by
      rw [torusCosCoeff_congr_ae hcoe, torusSinCoeff_congr_ae hcoe, complex_mFourierCoeff_ofReal_pr
        f (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) k, Complex.sq_norm,
        Complex.normSq_apply]
      simp [sq]
    have hw2 := one_add_periodicFreqSq_pow_pos (2 * Real.pi) 2 k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (one_add_periodicFreqSq_pow_pos _ 2 k).le
      (by positivity)), hcoeff_sq, mul_comm ((4 : ℝ) ^ 4 * C ^ 2), show
        (1 + periodicFreqSq (2 * Real.pi) k) ^ 2 * ‖mFourierCoeff (fun z : T3 ↦ (f z : ℂ)) k‖ ^ 2 =
        ((1 + periodicFreqSq (2 * Real.pi) k) ^ 2)⁻¹ * ((1 + periodicFreqSq (2 * Real.pi) k) ^ 4 *
          ‖mFourierCoeff (fun z : T3 ↦ (f z : ℂ)) k‖ ^ 2) by
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, ← mul_assoc, ← mul_assoc,
          inv_mul_cancel₀ hw2.ne', one_mul]]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)).trans <|
      (by ring : (4 : ℝ) ^ 4 * (‖k‖ ^ 4) ^ 2 * _ =
        (4 : ℝ) ^ 4 * (‖k‖ ^ 4 * ‖mFourierCoeff (fun z : T3 ↦ (f z : ℂ)) k‖) ^ 2)
      |>.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hC k) 2)
        (by positivity))) (inv_nonneg.2 hw2.le)
  let fH2 : H2Torus := ⟨fL2, hf_sob⟩
  refine ⟨fH2, df, fMem.coeFn_toLp, fun j ↦ funext (hdf_eq j), hdf_cd, fun j ↦ ?_⟩
  let fC : T3 → ℂ := fun z ↦ (f z : ℂ)
  let gC : T3 → ℂ := fun z ↦ (df j z : ℂ)
  let w : Fin 3 → ℝ := (2 * Real.pi)⁻¹ • (Pi.single j (1 : ℝ) : Fin 3 → ℝ)
  have hfg (z : T3) :
      HasDerivAt (fun t : ℝ ↦ fC (z + fun i ↦ ((t * w i : ℝ) : UnitAddCircle))) (gC z) 0 := by
    obtain ⟨x, rfl⟩ := toTorus_surjective_pr z
    have hshift (t : ℝ) : (toTorus x + fun i ↦ ((t * w i : ℝ) : UnitAddCircle)) =
        toTorus (x + t • EuclideanSpace.single j (1 : ℝ)) := by
      rw [toTorus_add, toTorus_smul_single]; congr 1; funext i
      by_cases hi : i = j <;> simp [w, hi, mul_comm, div_eq_inv_mul]
    rw [show (fun t : ℝ ↦ fC (toTorus x + fun i ↦ ((t * w i : ℝ) : UnitAddCircle))) =
        fun t ↦ (liftTorus f (x + t • EuclideanSpace.single j (1 : ℝ)) : ℂ) from
        funext fun t ↦ by simp only [fC, hshift t, liftTorus_apply],
      show gC (toTorus x) = (liftTorus (df j) x : ℂ) by simp only [gC, liftTorus_apply]]
    have hlin : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
    have hder : HasDerivAt (fun t : ℝ ↦ liftTorus f (x + t • EuclideanSpace.single j (1 : ℝ)))
        (liftTorus (df j) x) 0 := by
      rw [hdf_eq j x]
      exact ((hf.differentiable (by simp) _).hasFDerivAt.congr_fderiv
        (by rw [zero_smul, add_zero])).comp_hasDerivAt 0 hlin
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hder
  have hm := TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt
    (by fun_prop : Continuous fC) (by fun_prop : Continuous gC) hfg
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast twoPi_pos_pr.ne'
  have hm_eq (k : Fin 3 → ℤ) :
      ((torusCosCoeff (df j : T3 → ℝ) k : ℝ) : ℂ) +
        ((torusSinCoeff (df j : T3 → ℝ) k : ℝ) : ℂ) * I =
      ((k j : ℂ) * I) * (((torusCosCoeff (f : T3 → ℝ) k : ℝ) : ℂ) +
        ((torusSinCoeff (f : T3 → ℝ) k : ℝ) : ℂ) * I) := by
    have hmk := hm k
    have hsum_w : (∑ i : Fin 3, (k i : ℂ) * (w i : ℂ)) = (k j : ℂ) * ((2 * Real.pi : ℂ)⁻¹) := by
      rw [Finset.sum_eq_single j (fun _ _ hi ↦ by simp [w, hi])
        (fun h ↦ absurd (Finset.mem_univ j) h)]; simp [w]
    rwa [show (2 * ↑Real.pi * I * ∑ i : Fin 3, (k i : ℂ) * (w i : ℂ)) = (k j : ℂ) * I by
        rw [hsum_w]; field_simp [hpi], smul_eq_mul,
      complex_mFourierCoeff_ofReal_pr f
        (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) k,
      complex_mFourierCoeff_ofReal_pr (df j)
        ((df j).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) k] at hmk
  let gMem : MemLp (df j : T3 → ℝ) 2 torusMeasure :=
    (df j).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hf_coe := (ae_periodicBoxMeasure_iff twoPi_pos_pr).1 fMem.coeFn_toLp
  have hg_coe := (ae_periodicBoxMeasure_iff twoPi_pos_pr).1 gMem.coeFn_toLp
  have hfc (k : Fin 3 → ℤ) : torusCosCoeff fL2 k = torusCosCoeff (f : T3 → ℝ) k :=
    torusCosCoeff_congr_ae hf_coe k
  have hfs (k : Fin 3 → ℤ) : torusSinCoeff fL2 k = torusSinCoeff (f : T3 → ℝ) k :=
    torusSinCoeff_congr_ae hf_coe k
  have hgc (k : Fin 3 → ℤ) :
      torusCosCoeff (gMem.toLp (df j : T3 → ℝ) : T3 → ℝ) k = torusCosCoeff (df j : T3 → ℝ) k :=
    torusCosCoeff_congr_ae hg_coe k
  have hgs (k : Fin 3 → ℤ) :
      torusSinCoeff (gMem.toLp (df j : T3 → ℝ) : T3 → ℝ) k = torusSinCoeff (df j : T3 → ℝ) k :=
    torusSinCoeff_congr_ae hg_coe k
  have hl2_eq : (partialDeriv j fH2).val = gMem.toLp (df j : T3 → ℝ) := by
    refine eq_of_torusCoeff_eq_periodic twoPi_pos_pr (fun k ↦ ?_) fun k ↦ ?_
    · have hre := congrArg Complex.re (hm_eq k); simp at hre
      rw [torusCosCoeff_partialDeriv, show fH2.val = fL2 from rfl, hfs k, hgc k]
      linarith
    · have him := congrArg Complex.im (hm_eq k); simp at him
      rw [torusSinCoeff_partialDeriv, show fH2.val = fL2 from rfl, hfc k, hgs k]
      linarith
  rw [hl2_eq]
  exact gMem.coeFn_toLp

end Papers.arxiv_2301_07611
